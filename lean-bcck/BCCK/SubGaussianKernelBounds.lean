module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

/-! # Literal elementary consequences of the BCCK heat bounds

These isolate the all-point uniform and diagonal estimates from the original
sub-Gaussian profile. Bounds are on the heat kernel at positive time; they say
nothing about boundedness of the singular noise covariance.
-/

@[expose] public section

namespace BCCK.SubGaussianKernelBounds

variable {X : Type*} [MetricSpace X]

/-- The full sub-Gaussian upper estimate implies its genuine uniform heat bound. -/
theorem uniform_upper (p : ℝ → X → X → ℝ) (r dw c C : ℝ)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x y : X,
      p t x y ≤ C * t ^ (-r) * Real.exp (-(c *
        (dist x y ^ dw / t) ^ (1 / (dw - 1))))) :
    ∀ t > 0, ∀ x y : X, p t x y ≤ C * t ^ (-r) := by
  intro t ht x y
  have hpow : 0 ≤ (dist x y ^ dw / t) ^ (1 / (dw - 1)) :=
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _
  have he : Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc hpow))
  exact (hu t ht x y).trans
    (mul_le_of_le_one_right (mul_nonneg hC (Real.rpow_nonneg ht.le _)) he)

/-- The original lower profile gives the exact all-scale diagonal lower bound. -/
theorem diagonal_lower (p : ℝ → X → X → ℝ) (r dw c C : ℝ) (hdw : 1 < dw)
    (hl : ∀ t > 0, ∀ x y : X,
      c * t ^ (-r) * Real.exp (-(C *
        (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y) :
    ∀ t > 0, ∀ x : X, c * t ^ (-r) ≤ p t x x := by
  intro t ht x
  have hq : 0 < 1 / (dw - 1) := one_div_pos.mpr (sub_pos.mpr hdw)
  simpa only [dist_self, Real.zero_rpow (by linarith : dw ≠ 0), zero_div,
    Real.zero_rpow hq.ne', mul_zero, neg_zero, Real.exp_zero, mul_one] using hl t ht x x

end BCCK.SubGaussianKernelBounds
