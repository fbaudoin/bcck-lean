module
public import BCCK.WeightedBracketMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Sharp weighted section moments with the actual pointwise norms -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SharpSectionMoments

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (P : Measure Ω) (p : ℝ) (U : Ω × X → ℝ)

def sectionNorm (y : X) : ℝ := (∫ ω, |U (ω,y)| ^ p ∂P) ^ p⁻¹

def normalize (q : Ω × X) : ℝ := U q / sectionNorm P p U q.2

local notation "m" => sectionNorm P p U
local notation "N" => normalize P p U

omit [MeasurableSpace X] in
theorem sectionNorm_nonneg (y : X) : 0 ≤ m y :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

theorem sectionNorm_eq (hp : 0 < p) (hU : Measurable U) (y : X) :
    m y = lpNorm (fun ω ↦ U (ω,y)) (ENNReal.ofReal p) P := by
  have hm : Measurable (fun ω ↦ U (ω,y)) :=
    hU.comp (measurable_id.prodMk measurable_const)
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp only [sectionNorm, Real.norm_eq_abs]

omit [MeasurableSpace X] in
theorem sectionNorm_pow (hp : 0 < p) (y : X) :
    (m y)^p = ∫ ω, |U (ω,y)| ^ p ∂P := by
  have h₀ : 0 ≤ ∫ ω, |U (ω,y)| ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [sectionNorm, ← Real.rpow_mul h₀, inv_mul_cancel₀ hp.ne', Real.rpow_one]

variable [SFinite P]

theorem measurable_sectionNorm (hU : Measurable U) : Measurable m :=
  (((hU.norm.pow_const p).stronglyMeasurable.integral_prod_left' (μ := P)).measurable).pow_const _

theorem measurable_normalize (hU : Measurable U) : Measurable N :=
  hU.div ((measurable_sectionNorm P p U hU).comp measurable_snd)

omit [MeasurableSpace X] [SFinite P] in
theorem normalized_moment (hp : 0 < p) (y : X)
    (hi : Integrable (fun ω ↦ |U (ω,y)| ^ p) P) :
    Integrable (fun ω ↦ |N (ω,y)| ^ p) P ∧
      (∫ ω, |N (ω,y)| ^ p ∂P) ≤ 1 := by
  have hfun : (fun ω ↦ |N (ω,y)| ^ p) = fun ω ↦ |U (ω,y)| ^ p / (m y)^p := by
    funext ω
    rw [normalize, abs_div, abs_of_nonneg (sectionNorm_nonneg P p U y),
      Real.div_rpow (abs_nonneg _) (sectionNorm_nonneg P p U y)]
  rw [hfun]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div, sectionNorm_pow P p U hp y]
  by_cases h : (∫ ω, |U (ω,y)| ^ p ∂P) = 0
  · simp [h]
  · exact (div_self h).le

omit [MeasurableSpace X] [SFinite P] in
theorem reconstruct_ae (hp : 0 < p) (y : X)
    (hi : Integrable (fun ω ↦ |U (ω,y)| ^ p) P) :
    ∀ᵐ ω ∂P, U (ω,y) = m y * N (ω,y) := by
  by_cases h : m y = 0
  · have hzero : (∫ ω, |U (ω,y)| ^ p ∂P) = 0 := by
      rw [← sectionNorm_pow P p U hp y, h, Real.zero_rpow hp.ne']
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ Real.rpow_nonneg (abs_nonneg (U (ω,y))) p) hi).mp hzero
    filter_upwards [hae] with ω hω
    have hz : U (ω,y) = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' hω
    rw [hz, h, zero_mul]
  · exact Eventually.of_forall fun ω ↦ by
      change U (ω,y) = m y * (U (ω,y) / m y)
      field_simp

omit [SFinite P] in
/-- An exact moment bound implies the corresponding ordinary norm bound. -/
theorem lpNorm_le_of_moment {Q : Ω → ℝ} (hQ : AEMeasurable Q P)
    (hnQ : ∀ᵐ ω ∂P, 0 ≤ Q ω) {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (h : (∫ ω, Q ω ^ q ∂P) ≤ C^q) :
    lpNorm Q (ENNReal.ofReal q) P ≤ C := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hQ.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have hi : (∫ ω, ‖Q ω‖ ^ q ∂P) = ∫ ω, Q ω ^ q ∂P := by
    apply integral_congr_ae
    filter_upwards [hnQ] with ω hω
    rw [Real.norm_of_nonneg hω]
  rw [hi]
  have hpos : 0 ≤ ∫ ω, Q ω ^ q ∂P :=
    integral_nonneg_of_ae (hnQ.mono fun _ hω ↦ Real.rpow_nonneg hω q)
  have hr := Real.rpow_le_rpow hpos h (by positivity : 0 ≤ 1/q)
  rw [← Real.rpow_mul hC, show q * (1/q) = 1 by field_simp, Real.rpow_one] at hr
  simpa only [one_div] using hr

omit [SFinite P] in
/-- The exact weighted Minkowski bound with each normalized section moment at most one. -/
theorem weighted_norm_le {Z : Type*} [MeasurableSpace Z] [IsProbabilityMeasure P]
    {ρ : Measure Z} {A : Z → ℝ} (hmA : Measurable A) (hnA : ∀ z, 0 ≤ A z)
    (hiA : Integrable A ρ) {B : Z × Ω → ℝ} (hmB : Measurable B) (hnB : ∀ q, 0 ≤ B q)
    (q : ℝ) (hq : 1 ≤ q) (hiB : ∀ z, Integrable (fun ω ↦ B (z,ω)^q) P)
    (hbB : ∀ z, (∫ ω, B (z,ω)^q ∂P) ≤ 1)
    {Q : Ω → ℝ} (hmQ : AEMeasurable Q P)
    (hQ : ∀ᵐ ω ∂P, 0 ≤ Q ω ∧ Q ω ≤ ∫ z, A z * B (z,ω) ∂ρ) :
    Integrable (fun ω ↦ (Q ω)^q) P ∧ lpNorm Q (ENNReal.ofReal q) P ≤ ∫ z, A z ∂ρ := by
  have h := WeightedBracketMoments.moment_le hmA hnA hiA hmB hnB q hq 1 hiB hbB hmQ hQ
  exact ⟨h.1, lpNorm_le_of_moment P hmQ (hQ.mono fun _ hw ↦ hw.1) (zero_lt_one.trans_le hq)
    (integral_nonneg hnA) (by simpa only [one_mul] using h.2)⟩

omit [SFinite P] in
/-- Every signed section has a finite second moment under the source uniform bound. -/
theorem second_moment_le [IsProbabilityMeasure P] (hp : 2 ≤ p) (hU : Measurable U)
    (hi : ∀ y, Integrable (fun ω ↦ |U (ω,y)| ^ p) P)
    (C : ℝ) (hb : ∀ y, m y ≤ C) (y : X) :
    (∫⁻ ω, ENNReal.ofReal (U (ω,y)^2) ∂P) ≤ ENNReal.ofReal (1+C^p) := by
  have hm : Measurable (fun ω ↦ U (ω,y)^2) :=
    (hU.comp (show Measurable (fun ω : Ω ↦ (ω,y)) from measurable_id.prodMk measurable_const)).pow_const 2
  have hb' : (∫ ω, |U (ω,y)| ^ p ∂P) ≤ C^p := by
    rw [← sectionNorm_pow P p U (by linarith) y]
    exact Real.rpow_le_rpow (sectionNorm_nonneg P p U y) (hb y) (by linarith)
  have hr := PositiveAverageMoments.section_first hm (fun ω ↦ sq_nonneg (U (ω,y)))
    (p/2) (by linarith) (C^p)
    (by simpa only [WeightedBracketMoments.square_rpow] using hi y)
    (by simpa only [WeightedBracketMoments.square_rpow] using hb')
  rw [← ofReal_integral_eq_lintegral_ofReal hr.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hr.2

end BCCK.SharpSectionMoments
