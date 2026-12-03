module
public import BCCK.SemigroupTimeAverage
public import BCCK.ResolventForm

/-! # Exact averaged-time generator-core energy pairings

Time averages enter the actual full resolvent-range generator domain by a
proved endpoint equation. Their generator values and energy pairings are
literal time differences of the original semigroup. The same true contraction
generator also proves positivity of R−R², without a spectral premise.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupAveragedEnergy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "inj" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "D" => SymmetricResolventOperator.domain R
local notation "A" => SymmetricResolventOperator.operator R inj
local notation "avg" => SemigroupTimeAverage.average T

/-- The genuine time-average vector, with derived actual generator-domain membership. -/
def averagedCore (t : ℝ) (ht : 0 ≤ t) (f : H) : D :=
  ⟨avg t f, ⟨avg t f-t⁻¹ • (P t f-f),
    (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T hc hcon hadd hzero _ _).mp
      (SemigroupTimeAverage.hasRightDerivative_average T hc hcon hadd hzero t ht f)⟩⟩

theorem operator_averagedCore (t : ℝ) (ht : 0 ≤ t) (f : H) :
    A (averagedCore T hc hcon hadd hzero t ht f) = t⁻¹ • (P t f-f) := by
  let u := averagedCore T hc hcon hadd hzero t ht f
  have he := (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T hc hcon hadd hzero _ _).mp
    (SemigroupTimeAverage.hasRightDerivative_average T hc hcon hadd hzero t ht f)
  have hp : SymmetricResolventOperator.preimage R inj u = (u : H) - t⁻¹ • (P t f-f) := by
    apply inj
    exact (SymmetricResolventOperator.resolvent_preimage R inj u).trans he.symm
  change A u = _
  rw [SymmetricResolventOperator.operator_apply, hp, sub_sub_cancel]

theorem energy_pairing (t : ℝ) (ht : 0 ≤ t) (f : H) (v : D) :
    ResolventForm.energy R inj (averagedCore T hc hcon hadd hzero t ht f) v =
      t⁻¹ * inner ℝ (f-P t f) (v : H) := by
  rw [ResolventForm.energy, operator_averagedCore T hc hcon hsym hadd hzero, inner_smul_left,
    inner_sub_left, inner_sub_left]
  simp only [conj_trivial]
  ring

include hsym hadd hzero in
/-- Positivity of R−R² follows from the actual contraction generator's nonpositive sign. -/
theorem resolvent_defect_nonneg (f : H) : 0 ≤ inner ℝ f (R f - R (R f)) := by
  have h := SemigroupGeneratorGraph.inner_nonpos_of_rightDerivative T hcon hzero
    (SemigroupResolventEvolution.hasDerivWithinAt_zero T hc hcon hadd hzero f)
  rw [inner_sub_right] at h
  rw [inner_sub_right, ← SymmetricSemigroupResolvent.inner_operator T hc hcon hsym f (R f)]
  rw [← real_inner_comm f (R f)]
  linarith

def resolventDefect : H →L[ℝ] H := R - (R).comp R

include hsym hadd hzero in
theorem isPositive_resolventDefect : (resolventDefect T hc hcon).IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff (resolventDefect T hc hcon)).mpr
  constructor
  · intro u v
    change inner ℝ (R u-R (R u)) v = inner ℝ u (R v-R (R v))
    rw [inner_sub_left, inner_sub_right,
      SymmetricSemigroupResolvent.inner_operator T hc hcon hsym u v,
      SymmetricSemigroupResolvent.inner_operator T hc hcon hsym (R u) v,
      SymmetricSemigroupResolvent.inner_operator T hc hcon hsym u (R v)]
  · intro f
    change 0 ≤ inner ℝ (R f-R (R f)) f
    rw [real_inner_comm]
    exact resolvent_defect_nonneg T hc hcon hsym hadd hzero f
end BCCK.SemigroupAveragedEnergy
