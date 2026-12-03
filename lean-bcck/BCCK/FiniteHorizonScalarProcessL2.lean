module

public import BCCK.GivenChronologicalCreation
public import BCCK.ContinuousAdaptedPredictable

/-! # Finite-horizon product classes of actual scalar processes -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteHorizonScalarProcessL2

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]

local notation "τ" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => (τ).prod P

/-- The actual original-time cutoff, including the right endpoint. -/
def clip (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)

/-- Uniform terminal second moments give the integrated square on a finite time horizon. -/
theorem integrable_square (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ)
    (hm : Measurable (Function.uncurry u)) (hL : ∀ t, MemLp (u t) 2 P)
    (M : ℝ) (hM : ∀ t ∈ Ioc (0 : ℝ≥0) T, (∫ ω, u t ω ^ 2 ∂P) ≤ M) :
    Integrable (fun q : ℝ≥0 × Ω ↦ u q.1 q.2 ^ 2) (((τ).restrict (Ioc 0 T)).prod P) := by
  let _ : IsFiniteMeasure ((τ).restrict (Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hm₂ : Measurable (fun q : ℝ≥0 × Ω ↦ u q.1 q.2 ^ 2) := hm.pow_const 2
  apply (integrable_prod_iff hm₂.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun t ↦ (hL t).integrable_sq), ?_⟩
  apply (integrable_const M).mono' hm₂.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [Real.norm_eq_abs, abs_sq,
    abs_of_nonneg (integral_nonneg (fun ω ↦ sq_nonneg (u t ω)))]
  exact hM t ht

/-- The original joint square-integrable class is obtained without imposing a new field. -/
theorem memLp_clip (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ)
    (hm : Measurable (Function.uncurry u)) (hL : ∀ t, MemLp (u t) 2 P)
    (M : ℝ) (hM : ∀ t ∈ Ioc (0 : ℝ≥0) T, (∫ ω, u t ω ^ 2 ∂P) ≤ M) :
    MemLp (clip T u) 2 ν := by
  unfold clip
  apply (memLp_indicator_iff_restrict (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet).2
  rw [← Measure.restrict_prod_eq_prod_univ]
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  change Integrable (fun q : ℝ≥0 × Ω ↦ ‖u q.1 q.2‖ ^ 2) _
  simpa only [Real.norm_eq_abs, sq_abs] using integrable_square P T u hm hL M hM

/-- Exact norm bound for the original product representative on that finite horizon. -/
theorem norm_sq_clip (T : ℝ≥0) (u : ℝ≥0 → Ω → ℝ)
    (hm : Measurable (Function.uncurry u)) (hL : ∀ t, MemLp (u t) 2 P)
    (M : ℝ) (hM : ∀ t ∈ Ioc (0 : ℝ≥0) T, (∫ ω, u t ω ^ 2 ∂P) ≤ M) :
    ‖(memLp_clip P T u hm hL M hM).toLp (clip T u)‖ ^ 2 ≤ (T:ℝ) * M := by
  let f := (memLp_clip P T u hm hL M hM).toLp (clip T u)
  change ‖f‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  have he : (∫ q, f q * f q ∂ν) = ∫ q, clip T u q ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [(memLp_clip P T u hm hL M hM).coeFn_toLp] with q hq
    rw [hq, sq]
  rw [he]
  have hs : (fun q ↦ clip T u q ^ 2) =
      (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (fun q : ℝ≥0 × Ω ↦ u q.1 q.2 ^ 2) := by
    funext q
    by_cases hq : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
    · simp only [clip, indicator_of_mem hq]
      rfl
    · simp only [clip, indicator_of_notMem hq, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [hs, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← Measure.restrict_prod_eq_prod_univ, integral_prod _ (integrable_square P T u hm hL M hM)]
  let _ : IsFiniteMeasure ((τ).restrict (Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ M) (Ioc 0 T) τ := integrable_const M
  refine (integral_mono_ae (integrable_square P T u hm hL M hM).integral_prod_left
    hconst (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hM t ht)).trans_eq ?_
  simp [Measure.real, PAM.HilbertStepEnergy.timeMeasure_Ioc, smul_eq_mul]

end BCCK.FiniteHorizonScalarProcessL2
