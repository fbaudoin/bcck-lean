module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Two Jensen inequalities for actual nonnegative random path weights -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PAM.PositiveWeightComparison

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {ρ : Measure Z} {μ : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

/-- A uniform section expectation bound proves product integrability before Fubini. -/
theorem integrable_product {B : Z × Ω → ℝ} (hm : Measurable B)
    (hn : ∀ q, 0 ≤ B q) (hi : ∀ z, Integrable (fun ω ↦ B (z, ω)) μ)
    {C : ℝ} (hb : ∀ z, (∫ ω, B (z, ω) ∂μ) ≤ C) : Integrable B (ρ.prod μ) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall hi, ?_⟩
  apply (integrable_const C).mono' hm.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards [] with z
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
  rw [abs_of_nonneg (integral_nonneg (fun _ ↦ hn _))]
  exact hb z

/-- Actual probability path averaging has moments between one and the uniform path bound. -/
theorem probability_comparison {B : Z × Ω → ℝ} (hm : Measurable B)
    (hn : ∀ q, 0 ≤ B q) (hi : ∀ z, Integrable (fun ω ↦ B (z, ω)) μ)
    (he : ∀ z, (∫ ω, B (z, ω) ∂μ) = 1) {p C : ℝ} (hp : 1 ≤ p)
    (hip : ∀ z, Integrable (fun ω ↦ B (z, ω) ^ p) μ)
    (hb : ∀ z, (∫ ω, B (z, ω) ^ p ∂μ) ≤ C) :
    Integrable (fun ω ↦ (∫ z, B (z, ω) ∂ρ) ^ p) μ ∧
      1 ≤ (∫ ω, (∫ z, B (z, ω) ∂ρ) ^ p ∂μ) ∧
      (∫ ω, (∫ z, B (z, ω) ∂ρ) ^ p ∂μ) ≤ C := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hB := integrable_product (ρ := ρ) hm hn hi (fun z ↦ (he z).le)
  have hP := integrable_product (ρ := ρ) (hm.pow_const p)
    (fun q ↦ Real.rpow_nonneg (hn q) p) hip hb
  have hupper : ∀ᵐ ω ∂μ, (∫ z, B (z, ω) ∂ρ) ^ p ≤ ∫ z, B (z, ω) ^ p ∂ρ := by
    filter_upwards [hB.prod_left_ae, hP.prod_left_ae] with ω hω hωp
    exact (convexOn_rpow hp).map_integral_le
      ((continuous_id.rpow_const (fun _ ↦ Or.inr hp0)).continuousOn) isClosed_Ici
      (Filter.Eventually.of_forall (fun z ↦ hn (z, ω))) hω hωp
  have hpow : Integrable (fun ω ↦ (∫ z, B (z, ω) ∂ρ) ^ p) μ := by
    apply hP.integral_prod_right.mono'
      (hB.integral_prod_right.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    filter_upwards [hupper] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg (integral_nonneg (fun _ ↦ hn _)) p)]
    exact hω
  refine ⟨hpow, ?_, ?_⟩
  · have hj := (convexOn_rpow hp).map_integral_le
      ((continuous_id.rpow_const (fun _ ↦ Or.inr hp0)).continuousOn) isClosed_Ici
      (Filter.Eventually.of_forall (fun ω ↦ integral_nonneg (fun z ↦ hn (z, ω))))
      hB.integral_prod_right hpow
    rw [← integral_integral_swap (f := fun z ω ↦ B (z, ω)) hB] at hj
    simpa only [he, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.one_rpow]
      using hj
  · calc
      _ ≤ ∫ ω, ∫ z, B (z, ω) ^ p ∂ρ ∂μ :=
        integral_mono_ae hpow hP.integral_prod_right hupper
      _ = ∫ z, ∫ ω, B (z, ω) ^ p ∂μ ∂ρ := (integral_integral_swap hP).symm
      _ ≤ ∫ _ : Z, C ∂ρ := integral_mono hP.integral_prod_left (integrable_const C) hb
      _ = C := by simp

omit [IsProbabilityMeasure ρ] in
/-- Positive integrable weights retain the exact multiplicative moment constant.
Zero total weight is handled without division or a positivity hypothesis on the profile. -/
theorem weighted_comparison {A : Z → ℝ} (hmA : Measurable A) (hnA : ∀ z, 0 ≤ A z)
    (hiA : Integrable A ρ) {B : Z × Ω → ℝ} (hm : Measurable B)
    (hn : ∀ q, 0 ≤ B q) (hi : ∀ z, Integrable (fun ω ↦ B (z, ω)) μ)
    (he : ∀ z, (∫ ω, B (z, ω) ∂μ) = 1) {p C : ℝ} (hp : 1 ≤ p)
    (hip : ∀ z, Integrable (fun ω ↦ B (z, ω) ^ p) μ)
    (hb : ∀ z, (∫ ω, B (z, ω) ^ p ∂μ) ≤ C) :
    Integrable (fun ω ↦ (∫ z, A z * B (z, ω) ∂ρ) ^ p) μ ∧
      (∫ z, A z ∂ρ) ^ p ≤ (∫ ω, (∫ z, A z * B (z, ω) ∂ρ) ^ p ∂μ) ∧
      (∫ ω, (∫ z, A z * B (z, ω) ∂ρ) ^ p ∂μ) ≤ C * (∫ z, A z ∂ρ) ^ p := by
  let M := ∫ z, A z ∂ρ
  have hM0 : 0 ≤ M := integral_nonneg hnA
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  by_cases hM : M = 0
  · have hA : A =ᵐ[ρ] 0 := (integral_eq_zero_iff_of_nonneg hnA hiA).mp hM
    have hzero (ω : Ω) : (∫ z, A z * B (z, ω) ∂ρ) = 0 := by
      calc
        _ = ∫ _ : Z, (0 : ℝ) ∂ρ := by
          apply integral_congr_ae
          filter_upwards [hA] with z hz
          simp only [hz, Pi.zero_apply, zero_mul]
        _ = 0 := integral_zero _ _
    simp only [hzero, Real.zero_rpow hp0, show (∫ z, A z ∂ρ) = 0 from hM,
      integral_zero, mul_zero, le_refl, and_self]
    exact ⟨integrable_zero _ _ _, trivial⟩
  have hMpos := lt_of_le_of_ne hM0 (Ne.symm hM)
  let η := ρ.withDensity (fun z ↦ ENNReal.ofReal (A z / M))
  have hq : ∀ z, 0 ≤ A z / M := fun z ↦ div_nonneg (hnA z) hM0
  have : IsProbabilityMeasure η := by
    constructor
    dsimp only [η]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hiA.div_const M)
        (Filter.Eventually.of_forall hq), integral_div]
    change ENNReal.ofReal (M / M) = 1
    rw [div_self hM, ENNReal.ofReal_one]
  have hη (g : Z → ℝ) : (∫ z, g z ∂η) = (∫ z, A z * g z ∂ρ) / M := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (hmA.div_const M).ennreal_ofReal (Filter.Eventually.of_forall
        (fun z ↦ ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hq _), smul_eq_mul, div_mul_eq_mul_div, integral_div]
  have hh := probability_comparison (ρ := η) hm hn hi he hp hip hb
  have hscale (ω : Ω) : (∫ z, A z * B (z, ω) ∂ρ) ^ p =
      M ^ p * (∫ z, B (z, ω) ∂η) ^ p := by
    rw [hη, Real.div_rpow (integral_nonneg (fun z ↦ mul_nonneg (hnA z) (hn _))) hM0]
    exact (mul_div_cancel₀ _ ((Real.rpow_ne_zero hM0 hp0).mpr hM)).symm
  have hintegral : (∫ ω, (∫ z, A z * B (z, ω) ∂ρ) ^ p ∂μ) =
      M ^ p * (∫ ω, (∫ z, B (z, ω) ∂η) ^ p ∂μ) := by
    simp only [hscale, integral_const_mul]
  refine ⟨by simpa only [hscale] using hh.1.const_mul (M ^ p), ?_, ?_⟩
  · rw [hintegral]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh.2.1 (Real.rpow_nonneg hM0 p)
  · rw [hintegral, mul_comm C]
    exact mul_le_mul_of_nonneg_left hh.2.2 (Real.rpow_nonneg hM0 p)

end PAM.PositiveWeightComparison
