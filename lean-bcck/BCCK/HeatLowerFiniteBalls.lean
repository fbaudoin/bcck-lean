module

public import BCCK.HeatL2Operator
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Original heat lower bounds force finite mass of every metric ball

The literal original unit-time row integral and sub-Gaussian lower bound give a
positive lower density on each ball. Genuine row integrability and its finite
positive level sets prove finite ball mass, without an Ahlfors or ambient finite-
measure premise.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace BCCK.HeatLowerFiniteBalls
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (r dw c C : ℝ)
  (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hmass : ∀ x, (∫ y, p 1 x y ∂μ) = 1)
  (hlower : ∀ t > 0, ∀ x y,
    c * t ^ (-r) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)

include hdw hc hC hmass hlower in
theorem ball_lt_top (z : X) (R : ℝ) : μ (Metric.ball z R) < ∞ := by
  by_cases hR : 0 < R
  · let k := c * Real.exp (-(C * (R ^ dw) ^ (1 / (dw - 1))))
    have hk : 0 < k := mul_pos hc (Real.exp_pos _)
    have hlow : ∀ y ∈ Metric.ball z R, k ≤ p 1 z y := by
      intro y hy
      have hdist : dist z y ≤ R := by
        have hd : dist z y < R := by simpa only [Metric.mem_ball, dist_comm] using hy
        exact hd.le
      have hbase := Real.rpow_le_rpow dist_nonneg hdist (zero_lt_one.trans hdw).le
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg dw) hbase
        (one_div_pos.mpr (sub_pos.mpr hdw)).le
      have he : Real.exp (-(C * (R ^ dw) ^ (1 / (dw - 1)))) ≤
          Real.exp (-(C * (dist z y ^ dw) ^ (1 / (dw - 1)))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp hC.le))
      have hl := hlower 1 zero_lt_one z y
      simp only [Real.one_rpow, mul_one, div_one] at hl
      exact (mul_le_mul_of_nonneg_left he hc.le).trans hl
    have hi := HeatL2Operator.integrable_kernel_row μ (p 1) hmass z
    have hsub : Metric.ball z R ⊆ {y | k ≤ p 1 z y} := fun y hy ↦ hlow y hy
    exact (measure_mono hsub).trans_lt (hi.measure_ge_lt_top hk)
  · rw [Metric.ball_eq_empty.mpr (le_of_not_gt hR), measure_empty]
    exact ENNReal.zero_lt_top

end BCCK.HeatLowerFiniteBalls
