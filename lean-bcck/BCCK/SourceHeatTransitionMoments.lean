module

public import BCCK.HeatTailDilation
public import BCCK.HeatProbabilityTransition

/-! # Uniform transition moments for the original two-sided heat bounds -/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace BCCK.SourceHeatTransitionMoments

private theorem exp_power_bounded (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℝ, 0 ≤ z → z^a * Real.exp (-(b*z)) ≤ M := by
  have lim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a b hb
  have hd : ∀ᶠ z : ℝ in atTop, z^a * Real.exp (-(b*z)) < 1 := by
    simpa only [neg_mul] using lim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hd
  let B := max 1 A
  let M := max 1 (B^a)
  have hB : 0 ≤ B := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases h : z ≤ B
  · exact (mul_le_of_le_one_right (Real.rpow_nonneg hz _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hz)))).trans
      ((Real.rpow_le_rpow hz h ha).trans (le_max_right _ _))
  · exact (hA z ((le_max_right 1 A).trans (le_of_not_ge h))).le.trans (le_max_left _ _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

local notation "η" => (1 / (dw - 1))
local notation "θ" => HeatTailDilation.dilation η c C
local notation "A" => HeatTailDilation.prefactor r η c C
local notation "T" => HeatProbabilityTransition.transition μ p k

include hdw hc hC hl hu in
/-- The actual all-start transition rows have the moment of order `2 * dw`
bounded by a structural constant times time squared. -/
theorem row_second_scale :
    ∃ L : ℝ≥0, ∀ (t : ℝ≥0), 0 < t → ∀ x,
      (∫⁻ y, edist x y ^ (2*dw) ∂T t x) ≤ (L : ℝ≥0∞) * (t : ℝ≥0∞)^(2 : ℝ) := by
  obtain ⟨M,hM,hMax⟩ := exp_power_bounded (2 * (dw - 1)) (c / 2)
    (mul_nonneg two_pos.le (sub_pos.mpr hdw).le) (half_pos hc)
  have hA := HeatTailDilation.prefactor_pos r (q := η) hc hC
  let L : ℝ≥0 := ⟨A*M, (mul_pos hA hM).le⟩
  refine ⟨L, fun t ht x ↦ ?_⟩
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hθ : 0 < θ := HeatTailDilation.dilation_pos (q := η) hc hC
  let s : ℝ≥0 := ⟨θ*(t:ℝ), (mul_pos hθ ht').le⟩
  have hs : 0 < s := mul_pos hθ ht'
  have hn (y : X) : 0 ≤ p (θ*(t:ℝ)) x y := k.nonneg _ (mul_pos hθ ht') _ _
  have hmoment (y : X) :
      dist x y ^ (2*dw) * p (t:ℝ) x y ≤
        ((L : ℝ) * (t : ℝ)^2) * p (s:ℝ) x y := by
    let distPower := dist x y ^ dw
    let z := (distPower / (t:ℝ))^η
    have hdp : 0 ≤ distPower := Real.rpow_nonneg dist_nonneg _
    have hz : 0 ≤ z := Real.rpow_nonneg (div_nonneg hdp ht'.le) _
    have hE : (dist x y) ^ (2 * dw) = (t : ℝ)^2 * z^(2*(dw-1)) := by
      have hη : η * (2 * (dw - 1)) = 2 := by field_simp [ne_of_gt (sub_pos.mpr hdw)]
      dsimp only [z]
      rw [← Real.rpow_mul (div_nonneg hdp ht'.le), hη, Real.rpow_two, div_pow, ← mul_div_assoc,
        mul_comm ((t:ℝ)^2), mul_div_cancel_right₀ _ (pow_ne_zero _ ht'.ne')]
      change (dist x y) ^ (2 * dw) = ((dist x y) ^ dw)^2
      rw [← Real.rpow_two ((dist x y)^dw), ← Real.rpow_mul dist_nonneg, mul_comm dw]
    have hComp := HeatTailDilation.comparison p r dw c C hdw hc hC hl hu t ht' x y
    have h := mul_le_mul_of_nonneg_left hComp (Real.rpow_nonneg (x := dist x y) dist_nonneg (2*dw))
    change dist x y ^ (2*dw) * p (t:ℝ) x y ≤
      dist x y ^ (2*dw) * (A * Real.exp (-((c/2)*z)) * p (s:ℝ) x y) at h
    refine h.trans ?_
    rw [hE]
    change (t : ℝ)^2 * z^(2*(dw-1)) * (A * Real.exp (-((c/2)*z)) * p (s:ℝ) x y)
      ≤ (A*M*(t:ℝ)^2) * p (s:ℝ) x y
    calc
      _ = (A*(t:ℝ)^2*p (s:ℝ) x y) * (z^(2*(dw-1))*Real.exp (-((c/2)*z))) := by ring
      _ ≤ (A*(t:ℝ)^2*p (s:ℝ) x y) * M :=
        mul_le_mul_of_nonneg_left (hMax z hz)
          (mul_nonneg (mul_nonneg hA.le (sq_nonneg _)) (hn _))
      _ = _ := by ring
  have hm : Measurable (fun y : X ↦ edist x y ^ (2 * dw)) :=
    (show Continuous (fun y : X ↦ edist x y) from continuous_const.edist continuous_id).measurable.pow_const _
  rw [HeatProbabilityTransition.transition_pos μ p k t ht x,
    lintegral_withDensity_eq_lintegral_mul _ (HeatProbabilityTransition.density_row μ p k t x) hm]
  have hPoint (y : X) :
      HeatProbabilityTransition.density p t x y * edist x y^(2*dw) ≤
        ((L : ℝ≥0∞) * (t : ℝ≥0∞)^(2 : ℝ)) * HeatProbabilityTransition.density p s x y := by
    have hp : 0 ≤ 2 * dw := mul_nonneg two_pos.le (by linarith)
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp,
      HeatProbabilityTransition.density, HeatProbabilityTransition.density,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_two, ← ENNReal.ofReal_mul L.coe_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg L.coe_nonneg (sq_nonneg _)),
      ← ENNReal.ofReal_mul (k.nonneg _ ht' _ _), mul_comm (p _ _ _)]
    exact ENNReal.ofReal_le_ofReal (hmoment y)
  have hmass : (∫⁻ y, HeatProbabilityTransition.density p s x y ∂μ) = 1 := by
    change (∫⁻ y, ENNReal.ofReal (p (s:ℝ) x y) ∂μ) = _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [k.mass s (NNReal.coe_pos.mpr hs) x]; exact one_ne_zero))
      (ae_of_all μ (k.nonneg s (NNReal.coe_pos.mpr hs) x)),
      k.mass s (NNReal.coe_pos.mpr hs) x, ENNReal.ofReal_one]
  exact (lintegral_mono hPoint).trans_eq (by
    rw [lintegral_const_mul _ (HeatProbabilityTransition.density_row μ p k s x), hmass, mul_one])

end BCCK.SourceHeatTransitionMoments
