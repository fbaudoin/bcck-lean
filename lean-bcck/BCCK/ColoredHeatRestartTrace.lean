module
public import BCCK.ColoredWeightedSpatialTrace
public import BCCK.HeatTailDilation

/-! # Actual pathwise heat averages available at almost every potential restart time -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredWeightedSpatialTrace

private theorem exponential_le_polynomial (b k e : ℝ) (hb : 0 < b) (hk : 0 < k) (he : e ≤ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ≥ 0, Real.exp (-(b * r ^ k)) ≤ M * (1 + r) ^ e := by
  let d := -e
  have hd : 0 ≤ d := neg_nonneg.mpr he
  have hpow := tendsto_rpow_atTop hk
  have hLim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d / k) b hb).comp hpow
  have hEv : ∀ᶠ r in atTop, r ^ (k * (d / k)) * Real.exp (-(b * r^k)) < 1 := by
    filter_upwards [hLim.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)),
      eventually_ge_atTop (0:ℝ)] with r hr hr₀
    rw [Real.rpow_mul hr₀]
    simpa only [Function.comp_apply, neg_mul] using hr
  obtain ⟨B, hB⟩ := eventually_atTop.1 hEv
  let R := max 1 B
  have hR : 1 ≤ R := le_max_left ..
  let M := max ((1 + R) ^ d) (2 ^ d)
  have hM : 0 < M := (Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) d).trans_le (le_max_right ..)
  refine ⟨M, hM, fun r hr ↦ ?_⟩
  have hs : 0 < (1 + r) ^ d := Real.rpow_pos_of_pos (by linarith) _
  have heq : e = -d := (neg_neg e).symm
  rw [heq, Real.rpow_neg (by linarith : 0 ≤ 1 + r), ← div_eq_mul_inv, le_div_iff₀ hs]
  by_cases hrR : r ≤ R
  · have hE : Real.exp (-(b * r^k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le (Real.rpow_nonneg hr _)))
    calc
      _ ≤ (1+r)^d := mul_le_of_le_one_left hs.le hE
      _ ≤ (1+R)^d := Real.rpow_le_rpow (by linarith) (by linarith) hd
      _ ≤ M := le_max_left ..
  · have hRr := le_of_not_ge hrR
    have h₁ : 1 ≤ r := hR.trans hRr
    have hE := (hB r ((le_max_right 1 B).trans hRr)).le
    rw [show k * (d / k) = d by field_simp] at hE
    calc
      _ ≤ Real.exp (-(b * r^k)) * (2*r)^d :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hd)
          (Real.exp_pos _).le
      _ = 2^d * (r^d * Real.exp (-(b * r^k))) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr]
        ac_rfl
      _ ≤ 2^d := mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num) _) hE
      _ ≤ M := le_max_right ..

variable {X : Type*} [MetricSpace X]
  (p : ℝ → X → X → ℝ)
  (dh dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y : X, c * (t ^ (-dh/dw) *
    Real.exp (-(C*(dist x y ^ dw/t)^(1/(dw-1))))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y : X, p t x y ≤ C * (t ^ (-dh/dw) *
    Real.exp (-(c*(dist x y ^ dw/t)^(1/(dw-1))))))

local notation "qLag" => (1 / (dw - 1) : ℝ)
local notation "θ" => HeatTailDilation.dilation qLag c C

include hdw hc hC hlower hupper in
/-- An earlier positive heat row is bounded by a later row times any prescribed
negative polynomial weight when their lags are sufficiently separated. -/
theorem earlierHeat_le_weighted (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : θ * a ≤ b)
    (e : ℝ) (he : e ≤ 0) (x : X) :
    ∃ B : ℝ, 0 < B ∧ ∀ y : X, p a x y ≤ B * (traceWeight e x y * p b x y) := by
  have hq : 0 < qLag := one_div_pos.mpr (sub_pos.mpr hdw)
  have hθ := HeatTailDilation.dilation_pos (q := qLag) hc hC
  have hA : 0 < a^qLag := Real.rpow_pos_of_pos ha _
  let scale := (c / 2) / a^qLag
  have hscale : 0 < scale := div_pos (half_pos hc) hA
  obtain ⟨M, hM, hpol⟩ :=
    exponential_le_polynomial scale (dw*qLag) e hscale (mul_pos (by linarith) hq) he
  let A := (C * a^(-dh/dw)) / (c * b^(-dh/dw))
  have hA₀ : 0 < A := by unfold A; positivity
  refine ⟨A*M, mul_pos hA₀ hM, fun y ↦ ?_⟩
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  have hpow : (c / 2) * (d ^ dw / a) ^ qLag = scale * d ^ (dw*qLag) := by
    rw [Real.div_rpow (Real.rpow_nonneg hd _) ha.le, Real.rpow_mul hd]
    unfold scale
    ring
  have hcoeff : C * (d ^ dw / b) ^ qLag ≤ (c / 2) * (d ^ dw / a) ^ qLag := calc
    _ ≤ C * (d ^ dw / (θ*a)) ^ qLag := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hd _) hb.le)
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hd _) (mul_pos hθ ha) hab) hq.le
    _ = _ := HeatTailDilation.dilation_exponent dw qLag c C d a hq hc hC hd ha
  have hl : c * b ^ (-dh/dw) * Real.exp (-((c / 2) * (d ^ dw / a) ^ qLag)) ≤ p b x y := by
    refine le_trans ?_ (hlower b hb x y)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hcoeff))
    positivity
  have hn : 0 ≤ p b x y := (by positivity :
    0 ≤ c * b ^ (-dh/dw) * Real.exp (-((c / 2) * (d ^ dw / a) ^ qLag))).trans hl
  have hE := hpol d hd
  change Real.exp (-(scale * d^(dw*qLag))) ≤ M * traceWeight e x y at hE
  calc
    p a x y ≤ C * (a ^ (-dh/dw) * Real.exp (-(c * (d^dw/a)^qLag))) :=
      hupper a ha x y
    _ = (A * Real.exp (-((c / 2) * (d^dw/a)^qLag))) *
        (c * b ^ (-dh/dw) * Real.exp (-((c / 2) * (d^dw/a)^qLag))) := by
      have hAb : A * (c * b^(-dh/dw)) = C * a^(-dh/dw) := by
        unfold A
        field_simp
      rw [show (A * Real.exp (-((c / 2) * (d^dw/a)^qLag))) *
          (c * b ^ (-dh/dw) * Real.exp (-((c / 2) * (d^dw/a)^qLag))) =
          (A * (c * b^(-dh/dw))) * (Real.exp (-((c / 2) * (d^dw/a)^qLag)) *
            Real.exp (-((c / 2) * (d^dw/a)^qLag))) by ring,
        hAb, ← Real.exp_add, ← mul_assoc]
      congr 2
      ring
    _ ≤ (A * Real.exp (-((c / 2) * (d^dw/a)^qLag))) * p b x y :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (A*M) * (traceWeight e x y * p b x y) := by
      rw [hpow]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hA₀.le) hn]

variable [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (k : SourceHeatKernelProperties.Properties μ p)

include hdw hc hC hlower hupper in
/-- For each fixed later terminal, the original field at almost every prior
time/sample pair has an absolutely integrable spatial heat average. -/
theorem heatAverage_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] (α : ℝ) (hα : 0 < α) (ha : 2 * α < dh / dw)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p k.measurable) Ω P)
    (v : ColoredMildCompetitor.Field μ p k.measurable α D) (S : ℝ≥0) (x : X) :
    ∀ᵐ z ∂(GivenScalarIntegral.timeMeasure S).prod P,
      z.1 ∈ Ioo (0 : ℝ) S →
      Integrable (fun y ↦ p ((S:ℝ) - z.1) x y * v.value ((z.1.toNNReal,y),z.2)) μ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure

  let θ₀ := max 1 θ
  have hθ₀ : 1 ≤ θ₀ := le_max_left ..
  have hS : 0 ≤ (S : ℝ) := S.coe_nonneg
  let T : ℝ≥0 := ⟨(θ₀ + 1) * S, mul_nonneg (by linarith) hS⟩
  have hT : (T : ℝ) = (θ₀ + 1) * S := rfl
  have hST : (S : ℝ) ≤ T := by
    rw [hT]
    nlinarith [mul_nonneg (show 0 ≤ θ₀ by linarith) hS]
  have he : 2 * α * dw - dh ≤ 0 := by
    have h := (lt_div_iff₀ (by linarith : 0 < dw)).mp ha
    linarith
  have hmeasure : (GivenScalarIntegral.timeMeasure S).prod P ≤
      (GivenScalarIntegral.timeMeasure T).prod P :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hST) le_rfl) le_rfl
  have hglob := field_weighted_integrable μ p k dh dw c C hdw hc hC hlower hupper α hα ha D v T x x
  filter_upwards [hglob.filter_mono (ae_mono hmeasure)] with z hz hsz
  have hzT : z.1 ∈ Ioo (0:ℝ) T := ⟨hsz.1, hsz.2.trans_le hST⟩
  have hsep : θ * ((S : ℝ) - z.1) ≤ (T : ℝ) - z.1 := calc
    _ ≤ θ₀ * ((S : ℝ) - z.1) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 _) (sub_pos.mpr hsz.2).le
    _ ≤ _ := by
      rw [hT]
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ₀) hsz.1.le]
  obtain ⟨B,hB,hB₁⟩ := earlierHeat_le_weighted p dh dw c C hdw hc hC hlower hupper
    ((S:ℝ)-z.1) ((T:ℝ)-z.1) (sub_pos.mpr hsz.2) (sub_pos.mpr hzT.2) hsep _ he x
  have hi : Integrable (fun y ↦ B * (traceWeight (2*α*dw-dh) x y *
      (p ((T:ℝ)-z.1) x y * v.value ((z.1.toNNReal,y),z.2)))) μ := by
    apply Integrable.const_mul _ B
    simpa only [ColoredMildCompetitor.integrand, AdditiveHeatConvolution.kernel, ite_eq_left hzT] using hz
  have hm : Measurable (fun y ↦ p ((S:ℝ)-z.1) x y * v.value ((z.1.toNNReal,y),z.2)) :=
    (k.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
      (v.measurable_value.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
  apply hi.mono hm.aestronglyMeasurable
  filter_upwards [] with y
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB.le,
    abs_of_nonneg (k.nonneg _ (sub_pos.mpr hsz.2) _ _),
    abs_of_nonneg (k.nonneg _ (sub_pos.mpr hzT.2) _ _),
    abs_of_nonneg (show 0 ≤ traceWeight (2*α*dw-dh) x y by unfold traceWeight; positivity)]
  calc
    _ ≤ (B * (traceWeight (2*α*dw-dh) x y * p ((T:ℝ)-z.1) x y)) *
        |v.value ((z.1.toNNReal,y),z.2)| :=
      mul_le_mul_of_nonneg_right (hB₁ y) (abs_nonneg _)
    _ = _ := by ring

end BCCK.ColoredWeightedSpatialTrace
