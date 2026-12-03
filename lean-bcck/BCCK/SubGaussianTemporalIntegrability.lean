module
public import BCCK.RieszKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The exact large-time finiteness threshold of the original Riesz heat integral -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

namespace BCCK.SubGaussianTemporalIntegrability

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (dh dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y : X, c * (t ^ (-dh/dw) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1/(dw-1))))) ≤ p t x y)

include hdw hc hC hl in
/-- After the travel-time scale, the lower heat bound gives the same time power at every fixed pair. -/
theorem large_time_lower (x y : X) (t : ℝ) (ht : 0 < t) (hD : dist x y^dw ≤ t) :
    (c*Real.exp (-C))*t^(-dh/dw) ≤ p t x y := by
  have hq : 0 < 1/(dw-1) := one_div_pos.mpr (sub_pos.mpr hdw)
  have hratio : 0 ≤ dist x y^dw/t := div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le
  have hratio1 : dist x y^dw/t ≤ 1 := (div_le_one₀ ht).mpr hD
  have he : (dist x y^dw/t)^(1/(dw-1)) ≤ 1 := Real.rpow_le_one hratio hratio1 hq.le
  have hE : Real.exp (-C) ≤ Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) := by
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left he hC.le
    linarith
  calc
    _ = c*(t^(-dh/dw)*Real.exp (-C)) := by ring
    _ ≤ c*(t^(-dh/dw)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg ht.le _)) hc.le
    _ ≤ _ := hl t ht x y

include hdw hc hC hl in
/-- The entire Gamma-normalized Riesz kernel diverges at and beyond the large-time threshold. -/
theorem kernel_eq_top (x y : X) {γ : ℝ} (hγ : 0 < γ) (hγr : dh/dw ≤ γ) :
    RieszKernel.kernel γ p x y = ⊤ := by
  let T := max 1 (dist x y^dw)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  let e := γ-1-dh/dw
  let b := c*Real.exp (-C)
  have hb : 0 < b := mul_pos hc (Real.exp_pos _)
  have hpow : (∫⁻ t in Ioi T, ENNReal.ofReal (t^e)) = ∞ := by
    by_contra hne
    have hnonneg : ∀ᵐ t ∂(volume.restrict (Ioi T)), 0 ≤ t^e := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hT.trans ht).le _
    have hI : IntegrableOn (fun t : ℝ ↦ t^e) (Ioi T) :=
      ⟨(measurable_id.pow_const e).aestronglyMeasurable,
       (hasFiniteIntegral_iff_ofReal hnonneg).mpr (lt_top_iff_ne_top.mpr hne)⟩
    have hlt := (integrableOn_Ioi_rpow_iff hT).mp hI
    dsimp only [e] at hlt
    linarith
  have hmono : (∫⁻ t in Ioi T, ENNReal.ofReal (b*t^e)) ≤
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(γ-1)*p t x y) := by
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi hT.le))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 := hT.trans ht
    have h := mul_le_mul_of_nonneg_left
      (large_time_lower p dh dw c C hdw hc hC hl x y t ht0 ((le_max_right _ _).trans ht.le))
      (Real.rpow_nonneg ht0.le (γ-1))
    apply ENNReal.ofReal_le_ofReal
    convert h using 1
    dsimp only [e,b]
    rw [show γ-1-dh/dw = (γ-1)+(-dh/dw) by ring, Real.rpow_add ht0]
    ring
  have hbstop : (∫⁻ t in Ioi T, ENNReal.ofReal (b*t^e)) = ∞ := by
    simp_rw [ENNReal.ofReal_mul hb.le]
    have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t^e)) := (measurable_id.pow_const e).ennreal_ofReal
    rw [lintegral_const_mul _ hm,hpow,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hb).ne']
  rw [hbstop,top_le_iff] at hmono
  rw [RieszKernel.kernel,hmono,ENNReal.mul_top (ENNReal.ofReal_pos.mpr
    (inv_pos.mpr (Real.Gamma_pos_of_pos hγ))).ne']

variable [MeasurableSpace X]
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hu : ∀ t > 0, ∀ x y : X, C * (t ^ (-dh/dw) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1/(dw-1))))) ≥ p t x y)

include hdw hc hC hl hp hu in
/-- The original off-diagonal Riesz integral is finite exactly at the stated positive orders. -/
theorem kernel_lt_top_iff (x y : X) (hxy : x ≠ y) {γ : ℝ} (hγ : 0 < γ) :
    RieszKernel.kernel γ p x y < ⊤ ↔ γ < dh/dw := by
  constructor
  · intro h
    by_contra! hn
    exact h.ne (kernel_eq_top p dh dw c C hdw hc hC hl x y hγ hn)
  · intro hn
    obtain ⟨_,b,_,_,h⟩ := RieszKernel.two_sided p hp dh dw γ c C hdw hγ hn hc hC hl hu
    exact (h x y hxy).2.trans_lt ENNReal.ofReal_lt_top

end BCCK.SubGaussianTemporalIntegrability
