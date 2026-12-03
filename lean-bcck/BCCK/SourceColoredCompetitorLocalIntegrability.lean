module
public import BCCK.ColoredCompetitorLocalIntegrability
public import BCCK.SourceHeatKernelProperties

/-! # Local integrability of the raw colored field on the original space -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceColoredCompetitorLocalIntegrability

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (dh dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y, c * (t ^ (-dh/dw) *
    Real.exp (-(C*(dist x y ^ dw/t)^(1/(dw-1))))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C * (t ^ (-dh/dw) *
    Real.exp (-(c*(dist x y ^ dw/t)^(1/(dw-1))))))

include k hdw hc hC hlower hupper in
/-- The literal absolute covariance has a positive uniform lower bound on
bounded separation, including the infinite diagonal. -/
theorem covariance_lower (α : ℝ) (hα : 0 < α) (ha : 2*α < dh/dw)
    (R : ℝ) (hR : 0 < R) :
    ∃ a : ℝ≥0∞, a ≠ 0 ∧ ∀ x y : X, dist x y ≤ R →
      a ≤ AdmissibleTests.covariance μ (RieszKernel.kernel α p) x y := by
  obtain ⟨a,b,ha₀,_,h⟩ := RieszKernel.two_sided p k.measurable dh dw (2*α) c C
    hdw (by positivity) ha hc hC hlower hupper
  have hx : 2*α*dw - dh ≤ 0 := by
    have h := (lt_div_iff₀ (by linarith : 0 < dw)).mp ha
    linarith
  let d := ENNReal.ofReal (a * R ^ (2*α*dw-dh))
  refine ⟨d,(ENNReal.ofReal_pos.mpr (mul_pos ha₀ (Real.rpow_pos_of_pos hR _))).ne',?_⟩
  intro x y hy
  rw [RieszConvolution.factor_covariance μ α hα p k.measurable k.nonneg k.symmetric k.chapman]
  by_cases he : x = y
  · subst y
    rw [RieszDiagonal.kernel_eq_top p (2*α) (dh/dw) c (by positivity) hc x]
    · exact le_top
    · intro t ht
      have hd := hlower t ht x x
      rw [dist_self,Real.zero_rpow (by linarith : dw ≠ 0),zero_div,
        Real.zero_rpow (div_ne_zero one_ne_zero (sub_ne_zero.mpr hdw.ne')),
        mul_zero,neg_zero,Real.exp_zero,mul_one] at hd
      simpa only [neg_div] using hd
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (dist_pos.mpr he) hy hx) ha₀.le)).trans (h x y he).1

include hdw hc hC hlower in
omit [MeasurableSpace X] in
/-- Each fixed positive-time heat row is bounded uniformly below on every bounded region. -/
theorem heat_lower (t : ℝ) (ht : 0 < t) (x : X) (R : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ y : X, dist x y ≤ R → b ≤ p t x y := by
  let b := c * (t ^ (-dh/dw) * Real.exp (-(C*(R ^ dw/t)^(1/(dw-1)))))
  refine ⟨b, by dsimp [b]; positivity, fun y hy ↦ le_trans ?_ (hlower t ht x y)⟩
  dsimp [b]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hy (by linarith)) ht.le)
  exact (div_pos one_pos (by linarith : 0 < dw - 1)).le

include hdw hc hC hlower hupper in
/-- The original raw colored field is spatially integrable on every bounded
measurable region at almost every interior time and sample in each horizon. -/
theorem field_locally_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] (α : ℝ) (hα : 0 < α) (ha : 2*α < dh/dw)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p k.measurable) Ω P)
    (u : ColoredMildCompetitor.Field μ p k.measurable α D) (T : ℝ≥0) (x : X) :
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      q.1 ∈ Ioo (0 : ℝ) T →
      ∀ A : Set X, MeasurableSet A → (∃ R : ℝ, 0 < R ∧ ∀ y ∈ A, dist x y ≤ R) →
        IntegrableOn (fun y ↦ u.value ((q.1.toNNReal,y),q.2)) A μ := by
  filter_upwards [u.admissible T x] with q hadm
  intro hq A hA hbounded
  obtain ⟨R,hR,hRle⟩ := hbounded
  obtain ⟨a,ha₀,H⟩ := covariance_lower μ p k dh dw c C hdw hc hC hlower hupper α hα ha
    (2*R) (by positivity)
  obtain ⟨b,hb,hw⟩ := heat_lower p dh dw c C hdw hc hC hlower
    ((T:ℝ)-q.1) (sub_pos.mpr hq.2) x R
  have hmeas : Measurable (fun y ↦ u.value ((q.1.toNNReal,y),q.2)) :=
    u.measurable_value.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  refine ColoredCompetitorLocalIntegrability.integrableOn_of_weighted_admissible μ
    hA hmeas hadm ha₀ (fun y hy z hz ↦ H y z ?_) hb (fun y hy ↦ ?_)
  · have h := dist_triangle y x z
    rw [dist_comm y x] at h
    linarith [hRle y hy,hRle z hz]
  · show b ≤ AdditiveHeatConvolution.kernel p T x (q.1,y)
    simpa only [AdditiveHeatConvolution.kernel, ite_eq_left hq] using hw y (hRle y hy)

end BCCK.SourceColoredCompetitorLocalIntegrability
