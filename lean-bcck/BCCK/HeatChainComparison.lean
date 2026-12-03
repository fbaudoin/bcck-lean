module
public import BCCK.HeatChainAction
public import BCCK.HeatProfileDilation

/-! # Dilated original heat products and their exact endpoint decay -/
@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace BCCK.HeatChainComparison

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "q" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale q (c/2) C
local notation "B" => HeatProfileDilation.constant r q (c/2) c C
local notation "E" => fun t (x y : X) ↦ (dist x y^dw/t)^q

include hdw hc hC hl hu in
/-- One source segment keeps half of its original action and uses the same fixed dilation. -/
theorem segment_le (t : ℝ) (ht : 0 < t) (x y : X) :
    p t x y ≤ C*B*Real.exp (-(c/2*(E) t x y))*p (σ*t) x y := by
  have hp := HeatProfileDilation.profile_bound p r dw q c C
    (one_div_pos.mpr (sub_pos.mpr hdw)) hc hC hl (c/2) (half_pos hc) t ht x y
  have h := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hC.le (Real.exp_pos (-(c/2*(E) t x y))).le)
  apply (hu t ht x y).trans
  convert h using 1
  · calc
      _ = C*t^(-r)*Real.exp (-(c/2*(E) t x y)-(c/2*(E) t x y)) := by
        congr 1
        congr 1
        ring
      _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring
  · ring

include hdw hc hC hl hu in
/-- The product of actual chain factors retains the exact endpoint stretched-exponential action. -/
theorem product_le (z : ℕ → X) (n : ℕ) (s : ℕ → ℝ) (hs : ∀ i < n, 0 < s i)
    (ht : 0 < ∑ i ∈ range n,s i) :
    (∏ i ∈ range n,p (s i) (z i) (z (i+1))) ≤
      (C*B)^n * Real.exp (-(c/2*(E) (∑ i ∈ range n,s i) (z 0) (z n))) *
        ∏ i ∈ range n,p (σ*s i) (z i) (z (i+1)) := by
  let a := fun i : ℕ ↦ (E) (s i) (z i) (z (i+1))
  let v := fun i : ℕ ↦ p (σ*s i) (z i) (z (i+1))
  have hp : ∀ i ∈ range n, 0 ≤ p (s i) (z i) (z (i+1)) :=
    fun i hi ↦ HeatTailDilation.heat_nonneg p r dw c C hc hl (s i) (hs i (mem_range.mp hi)) _ _
  have hv : ∀ i ∈ range n, 0 ≤ v i := by
    intro i hi
    exact HeatTailDilation.heat_nonneg p r dw c C hc hl _ (mul_pos
      (HeatProfileDilation.scale_pos q (c/2) C (half_pos hc) hC) (hs i (mem_range.mp hi))) _ _
  calc
    _ ≤ ∏ i ∈ range n,C*B*Real.exp (-(c/2*a i))*v i :=
      prod_le_prod₀ hp (fun i hi ↦ segment_le p r dw c C hdw hc hC hl hu (s i) (hs i (mem_range.mp hi)) _ _)
    _ = (C*B)^n * Real.exp (-(c/2*(∑ i ∈ range n,a i))) * ∏ i ∈ range n,v i := by
      simp_rw [prod_mul_distrib,prod_const,card_range,← Real.exp_sum]
      rw [sum_neg_distrib,← mul_sum,mul_pow]
    _ ≤ _ := by
      have he := HeatChainAction.endpoint_le z n s dw hdw hs ht
      have hexp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he (half_pos hc).le))
      have hn : 0 ≤ (C*B)^n := pow_nonneg (mul_nonneg hC.le
        (HeatProfileDilation.constant_pos r q (c/2) c C (half_pos hc) hc hC).le) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hn) (prod_nonneg hv)

end BCCK.HeatChainComparison
