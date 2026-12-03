module
public import BCCK.SemigroupCoreContraction
public import BCCK.SemigroupDifferenceForm
public import BCCK.SemigroupGeneratorDerivative

/-! # Actual core and time-average finite-energy comparisons

Differentiating the genuine orbit and integrating its half-time core energy
proves E_t(u) ≤ E(u). The bounded positive difference form I−T_t proves the
reverse approximation estimate E(avg_t f) ≤ E_t(f) for arbitrary original f.
All averages have derived actual generator membership. No spectral or
finite-energy characterization premise is supplied.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupEnergyEstimates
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
local notation "E" => ResolventForm.energy R inj
local notation "B" => SemigroupCoreContraction.coreAction T hc hcon hadd
local notation "av" => SemigroupAveragedEnergy.averagedCore T hc hcon hadd hzero

def finiteEnergy (t : ℝ) (f : H) : ℝ := (inner ℝ f f-inner ℝ f (P t f))/t

theorem half_energy (s : ℝ≥0) (u : D) :
    E (B (s/2) u) (B (s/2) u) = -inner ℝ (u : H) (T s (A u)) := by
  change -inner ℝ (A (B (s/2) u)) (T (s/2) u) = _
  rw [SemigroupCoreContraction.operator_coreAction T hc hcon hsym hadd hzero,hsym]
  have he := congrArg (fun L : H →L[ℝ] H ↦ L (u : H)) (hadd (s/2) (s/2))
  have hs : s/2+s/2 = s := by ring
  simp only [ContinuousLinearMap.comp_apply,hs] at he
  rw [he,← hsym s,real_inner_comm]

theorem core_finiteEnergy_le (t : ℝ) (ht : 0 < t) (u : D) :
    finiteEnergy T t (u : H) ≤ E u u := by
  have ho := SourceSemigroupKernelSymmetry.continuous_extend T hc
  have ha := SemigroupCoreContraction.hasRightDerivative_core T hc hcon hsym hadd hzero u
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (continuous_const.inner (ho (u : H))).continuousOn
    (fun s hs ↦ (innerSL ℝ (u : H)).hasFDerivAt.comp_hasDerivAt s
      (SemigroupGeneratorDerivative.hasDerivAt_time P
        (SourceSemigroupKernelSymmetry.extend_comp T hadd) ho ha s hs.1))
    ((continuous_const.inner (ho (A u))).intervalIntegrable 0 t)
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht.le
    ((continuous_const.inner (ho (A u))).neg.intervalIntegrable 0 t)
    (intervalIntegrable_const (c := E u u)) (fun s _ ↦ by
      have h := SemigroupCoreContraction.energy_action_le T hc hcon hsym hadd hzero (s.toNNReal/2) u
      rw [half_energy T hc hcon hsym hadd hzero s.toNNReal] at h
      exact h)
  change (∫ s in (0 : ℝ)..t, inner ℝ (u : H) (P s (A u))) =
    inner ℝ (u : H) (P t u)-inner ℝ (u : H) (P 0 u) at he
  simp only [Pi.neg_apply] at hi
  rw [intervalIntegral.integral_neg,he,intervalIntegral.integral_const] at hi
  have hz : P 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend,Real.toNNReal_zero] using hzero
  rw [hz,ContinuousLinearMap.id_apply] at hi
  simp only [sub_zero,smul_eq_mul] at hi
  apply (div_le_iff₀ ht).mpr
  nlinarith

theorem average_energy_le (t : ℝ) (ht : 0 < t) (f : H) :
    E (av t ht.le f) (av t ht.le f) ≤ finiteEnergy T t f := by
  let d := SemigroupDifferenceForm.form T t.toNNReal f f
  have ho := SourceSemigroupKernelSymmetry.continuous_extend T hc
  have hi : IntervalIntegrable (fun s : ℝ ↦ inner ℝ (f-P t f) (P s f)) volume 0 t :=
    (continuous_const.inner (ho f)).intervalIntegrable 0 t
  have hb (s : ℝ) : inner ℝ (f-P t f) (P s f) ≤ d := by
    have he := SemigroupDifferenceForm.cross_le T hcon hsym hadd t.toNNReal s.toNNReal f
    change inner ℝ f (P s f-P t (P s f)) ≤ d at he
    rw [inner_sub_right] at he
    have hs : inner ℝ (P t f) (P s f) = inner ℝ f (P t (P s f)) := by
      simpa only [SourceSemigroupKernelSymmetry.extend] using hsym t.toNNReal f (P s f)
    rw [inner_sub_left,hs]
    exact he
  have hint := intervalIntegral.integral_mono ht.le hi (intervalIntegrable_const (c := d)) hb
  rw [intervalIntegral.integral_const] at hint
  simp only [sub_zero,smul_eq_mul] at hint
  have he : E (av t ht.le f) (av t ht.le f) =
      t⁻¹*t⁻¹*(∫ s in (0 : ℝ)..t, inner ℝ (f-P t f) (P s f)) := by
    rw [SemigroupAveragedEnergy.energy_pairing T hc hcon hsym hadd hzero]
    change t⁻¹*inner ℝ (f-P t f) (t⁻¹ • (∫ s in (0 : ℝ)..t, P s f)) = _
    have hh := (innerSL ℝ (f-P t f)).intervalIntegral_comp_comm (μ := volume)
      ((ho f).intervalIntegrable 0 t)
    change (∫ s in (0 : ℝ)..t, inner ℝ (f-P t f) (P s f)) =
      inner ℝ (f-P t f) (∫ s in (0 : ℝ)..t, P s f) at hh
    rw [inner_smul_right,← hh]
    ring
  rw [he]
  calc
    _ ≤ t⁻¹*t⁻¹*(t*d) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = finiteEnergy T t f := by
      dsimp only [d,SemigroupDifferenceForm.form,LinearMap.mk₂_apply,finiteEnergy,
        SourceSemigroupKernelSymmetry.extend]
      rw [inner_sub_right]
      field_simp [ht.ne']
end BCCK.SemigroupEnergyEstimates
