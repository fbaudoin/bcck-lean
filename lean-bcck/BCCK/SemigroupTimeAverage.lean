module
public import BCCK.SemigroupGeneratorGraph
public import BCCK.SymmetricResolventOperator
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Actual time averages lie in the entire C0 semigroup generator domain

The resolvent orbit FTC proves exact endpoint identities for arbitrary original
vectors. Normalized time averages have the literal generator derivative and
converge strongly to the original vector. No generator-domain regularity of the
input, bounded generator or target approximation hypothesis is assumed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupTimeAverage
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon

def value (t : ℝ) (f : H) : H := ∫ s in (0 : ℝ)..t, P s f

include hc hcon hadd in
theorem resolvent_value (t : ℝ) (ht : 0 ≤ t) (f : H) :
    R (value T t f) = value T t (R f) := by
  rw [value, value, ← (R).intervalIntegral_comp_comm
    ((SourceSemigroupKernelSymmetry.continuous_extend T hc f).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact (SemigroupResolventEvolution.evolution_resolvent_comm T hc hcon hadd s hs.1 f).symm

include hc hcon hadd hzero in
theorem endpoint_identity (t : ℝ) (ht : 0 ≤ t) (f : H) :
    R (value T t f) - value T t f = R (P t f) - R f := by
  have ho := SourceSemigroupKernelSymmetry.continuous_extend T hc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (ho (R f)).continuousOn
    (fun s hs ↦ SemigroupResolventEvolution.hasDerivAt_evolution_resolvent T hc hcon hadd s hs.1 f)
    (((ho (R f)).sub (ho f)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub ((ho (R f)).intervalIntegrable 0 t)
    ((ho f).intervalIntegrable 0 t)] at he
  have hz : P 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using hzero
  rw [hz, ContinuousLinearMap.id_apply,
    SemigroupResolventEvolution.evolution_resolvent_comm T hc hcon hadd t ht f] at he
  exact (congrArg (fun u ↦ u - value T t f) (resolvent_value T hc hcon hadd t ht f)).trans he

include hc hcon hadd hzero in
theorem resolvent_equation (t : ℝ) (ht : 0 ≤ t) (f : H) :
    R (value T t f - (P t f-f)) = value T t f := by
  have he := sub_eq_iff_eq_add.mp (endpoint_identity T hc hcon hadd hzero t ht f)
  rw [map_sub, map_sub, he]
  abel

include hc hcon hadd hzero in
theorem hasRightDerivative (t : ℝ) (ht : 0 ≤ t) (f : H) :
    SemigroupGeneratorGraph.HasRightDerivative T (value T t f) (P t f-f) :=
  (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T hc hcon hadd hzero _ _).mpr
    (resolvent_equation T hc hcon hadd hzero t ht f)

include hc hcon hadd hzero in
theorem mem_generatorDomain (t : ℝ) (ht : 0 ≤ t) (f : H) :
    value T t f ∈ SemigroupGeneratorGraph.rightDomain T :=
  ⟨P t f-f,hasRightDerivative T hc hcon hadd hzero t ht f⟩

def average (t : ℝ) (f : H) : H := t⁻¹ • value T t f

include hc hcon hadd hzero in
theorem hasRightDerivative_average (t : ℝ) (ht : 0 ≤ t) (f : H) :
    SemigroupGeneratorGraph.HasRightDerivative T (average T t f) (t⁻¹ • (P t f-f)) := by
  apply (SemigroupGeneratorGraph.rightDerivative_iff_resolvent T hc hcon hadd hzero _ _).mpr
  change R (t⁻¹ • value T t f - t⁻¹ • (P t f-f)) = t⁻¹ • value T t f
  rw [← smul_sub, map_smul, resolvent_equation T hc hcon hadd hzero t ht f]

include hcon in
omit [CompleteSpace H] in
theorem norm_average_le (t : ℝ) (ht : 0 < t) (f : H) : ‖average T t f‖ ≤ ‖f‖ := by
  have hi : ‖value T t f‖ ≤ t * ‖f‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (fun s _ ↦ hcon s.toNNReal f)
    simpa only [value, SourceSemigroupKernelSymmetry.extend, sub_zero, abs_of_pos ht,
      mul_comm] using h
  rw [average, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ t⁻¹ * (t * ‖f‖) := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ht.le)
    _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

include hc hzero in
theorem tendsto_average (f : H) : Tendsto (fun t ↦ average T t f) (𝓝[>] 0) (𝓝 f) := by
  have ho := SourceSemigroupKernelSymmetry.continuous_extend T hc f
  have hi := intervalIntegral.integral_hasDerivAt_right (ho.intervalIntegrable 0 0)
    (ho.stronglyMeasurable.stronglyMeasurableAtFilter) ho.continuousAt
  have hz : P 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using hzero
  have hd : HasDerivAt (fun t ↦ value T t f) f 0 := by
    simpa only [value, hz, ContinuousLinearMap.id_apply] using hi
  simpa only [average, value, zero_add, intervalIntegral.integral_same, sub_zero]
    using hd.tendsto_slope_zero_right

end BCCK.SemigroupTimeAverage
