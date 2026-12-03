module

public import BCCK.RieszInwardAnnuli
public import BCCK.Parameters

/-! # The source's real near and far estimates for the original Riesz kernel -/

@[expose] public section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RieszInwardAnnuli

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The singular real radial power is integrable over the actual inner ball,
with the manuscript's geometric series as a literal bound. -/
theorem near_power_real (μ : Measure X) (dh C s : ℝ)
    (hs : 0 < s) (he : s < dh) (hC : 0 ≤ C)
    (hVol : ∀ x : X, ∀ R > 0, μ (ball x R) ≤ ENNReal.ofReal (C*R^dh))
    (z : X) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun y ↦ dist z y^(s-dh)) (ball z r) μ ∧
    (∫ y in ball z r, dist z y^(s-dh) ∂μ) ≤
      (C*(1/2:ℝ)^(s-dh))*r^s * ∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*s)) := by
  let H (y : X) := ENNReal.ofReal (dist z y^(s-dh))
  let W : ℝ := (C*(1/2:ℝ)^(s-dh))*r^s * ∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*s))
  have hT : 0 ≤ ∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*s)) := tsum_nonneg (fun _ ↦ by positivity)
  have hW : 0 ≤ W := by unfold W; positivity
  have hm : Measurable H := ((continuous_const.dist continuous_id).measurable.pow_const _).ennreal_ofReal
  have hle : (∫⁻ y in ball z r, H y ∂μ) ≤ ENNReal.ofReal W := by
    have h := near_lintegral μ dh C s 1 hs he hC zero_le_one hVol z r hr H
      (fun y _ ↦ by simp only [H, one_mul, le_refl])
    simpa only [one_mul] using h
  have hfin := hle.trans_lt ENNReal.ofReal_lt_top
  have htoReal (y : X) : (H y).toReal = dist z y^(s-dh) :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg dist_nonneg _)
  have hi : Integrable (fun y ↦ (H y).toReal) (μ.restrict (ball z r)) :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin.ne
  constructor
  · change Integrable (fun y ↦ dist z y^(s-dh)) (μ.restrict (ball z r))
    simpa only [htoReal] using hi
  · change (∫ y in ball z r, dist z y^(s-dh) ∂μ) ≤ W
    simp_rw [← htoReal]
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hfin.ne)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hW)

/-- The far part keeps the literal ball mass before its Ahlfors estimate. -/
theorem far_kernel_real (μ : Measure X) (e b : ℝ) (he : e < 0) (hb : 0 ≤ b)
    (x z : X) (K : X → ℝ≥0∞) (hKm : Measurable K) (hK : ∀ y ≠ z, K y ≤ ENNReal.ofReal (b * dist z y^e))
    (r : ℝ) (hr : 0 < r) (hfin : μ (ball x r) < ∞) :
    IntegrableOn (fun y ↦ (K y).toReal) (ball x r \ ball z r) μ ∧
    (∫ y in ball x r \ ball z r, (K y).toReal ∂μ) ≤
      b*r^e * μ.real (ball x r) := by
  let S := ball x r \ ball z r
  have hS : μ S < ∞ := (measure_mono sdiff_subset).trans_lt hfin
  have hW : 0 ≤ b*r^e := by positivity
  have hbound (y : X) (hy : y ∈ S) : ‖(K y).toReal‖ ≤ b*r^e := by
    have hd : r ≤ dist y z := le_of_not_gt hy.2
    have hne : y ≠ z := dist_pos.mp (hr.trans_le hd)
    have hPow : (dist z y)^e ≤ r^e := by
      rw [dist_comm z y]
      exact Real.rpow_le_rpow_of_nonpos hr hd he.le
    have hk : K y ≤ ENNReal.ofReal (b*r^e) :=
      (hK y hne).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hPow hb))
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hk).trans_eq (ENNReal.toReal_ofReal hW)
  have hSm : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  let hfinite : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  refine ⟨Integrable.of_bound hKm.ennreal_toReal.aestronglyMeasurable (b*r^e)
    ((ae_restrict_mem hSm).mono (fun y hy ↦ hbound y hy)), ?_⟩
  apply le_trans (le_abs_self _) _
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const hS hbound).trans
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hfin.ne (measure_mono sdiff_subset)) hW

/-- The exact source binders for the three dyadic proof steps, at order
\(2\alpha\) of the Gamma-normalized Riesz kernel and the original measure. -/
theorem source_near_far (μ : Measure X) (dh dw α Cμ c C : ℝ)
    (hdw : 2 ≤ dw) (hα : 0 < α) (hAd : Parameters.Admissible dh dw α)
    (hCμ : 0 < Cμ) (hc : 0 < c) (hC : 0 < C)
    (hVol : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (Cμ*r^dh))
    (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (hLower : ∀ t > 0, ∀ x y : X, c * (t^(-dh/dw) *
      Real.exp (-(C * (dist x y^dw/t)^(1/(dw-1))))) ≤ p t x y)
    (hUpper : ∀ t > 0, ∀ x y : X, p t x y ≤ C * (t^(-dh/dw) *
      Real.exp (-(c * (dist x y^dw/t)^(1/(dw-1)))))) :
    ∃ b : ℝ, 0 < b ∧
      (∀ (x z : X) (r : ℝ), 0 < r →
        IntegrableOn (fun y ↦ (RieszKernel.kernel (2*α) p z y).toReal) (ball x r \ ball z r) μ ∧
        (∫ y in ball x r \ ball z r, (RieszKernel.kernel (2*α) p z y).toReal ∂μ) ≤
          b*r^(2*α*dw-dh) * μ.real (ball x r)) ∧
      (∀ (z : X) (r : ℝ), 0 < r →
        IntegrableOn (fun y ↦ dist z y^(2*α*dw-dh)) (ball z r) μ ∧
        (∫ y in ball z r, dist z y^(2*α*dw-dh) ∂μ) ≤
          (Cμ*(1/2:ℝ)^(2*α*dw-dh))*r^(2*α*dw) *
            ∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*(2*α*dw)))) ∧
      Summable (fun j : ℕ ↦ (2:ℝ)^(-((j:ℝ)*(2*α*dw)))) ∧
      (∑' j : ℕ, (2:ℝ)^(-((j:ℝ)*(2*α*dw)))) = (1-(2:ℝ)^(-(2*α*dw)))⁻¹ := by
  have hdw0 : 0 < dw := (by norm_num : (0:ℝ) < 2).trans_le hdw
  have hgap : 2*α*dw < dh := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num) hdw0)).mp hAd.2.1
    nlinarith
  have hγ : 2*α < dh/dw := (lt_div_iff₀ hdw0).mpr hgap
  obtain ⟨a,b,ha,hb,hBounds⟩ := RieszKernel.two_sided p hp dh dw (2*α) c C
    ((by norm_num : (1:ℝ) < 2).trans_le hdw) (by positivity) hγ hc hC hLower hUpper
  have hs : 0 < 2*α*dw := by positivity
  refine ⟨b,hb,?_,fun z r hr ↦ near_power_real μ dh Cμ (2*α*dw) hs hgap hCμ.le hVol z r hr,
    geometric hs⟩
  intro x z r hr
  exact far_kernel_real μ (2*α*dw-dh) b (sub_neg.mpr hgap) hb.le x z
    (RieszKernel.kernel (2*α) p z)
    ((RieszKernel.measurable (2*α) p hp).comp (measurable_const.prodMk measurable_id))
    (fun y hy ↦ (hBounds z y hy.symm).2)
    r hr ((hVol x r hr).trans_lt ENNReal.ofReal_lt_top)

end BCCK.RieszInwardAnnuli
