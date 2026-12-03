module
public import BCCK.GasketCanonicalLower
public import BCCK.GasketCanonicalUpper

/-! # Two-sided canonical heat estimates and the gasket walk dimension -/

@[expose] public section
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalWalkDimension
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric

/-- The same structural constants serve the lower and upper estimates
of the actual canonical kernel, with the paper's walk exponent. -/
theorem walk_dimension :
    walk = Real.log 5 / Real.log 2 ∧ 2 ≤ walk ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : Space,
      c * t^(-(hausdorff/walk)) * Real.exp (-C*((distance x y)^walk/t)^(1/(walk-1))) ≤
        GasketCanonicalHeat.kernel t x y ∧
      GasketCanonicalHeat.kernel t x y ≤
        C * t^(-(hausdorff/walk)) * Real.exp (-c*((distance x y)^walk/t)^(1/(walk-1))) := by
  obtain ⟨c₁,C₁,hc₁,hC₁,hlower⟩ := GasketCanonicalLower.subgaussian_lower
  obtain ⟨C₂,c₂,hC₂,hc₂,hupper⟩ := GasketCanonicalUpper.subgaussian_upper
  let c := min c₁ c₂
  let C := max C₁ C₂
  refine ⟨rfl,two_le_walk,c,C,lt_min hc₁ hc₂,hC₁.trans_le (le_max_left _ _),?_⟩
  intro t ht x y
  let F := t^(-(hausdorff/walk))
  let Q := ((distance x y)^walk/t)^(1/(walk-1))
  have hF : 0 ≤ F := Real.rpow_nonneg ht.le _
  have hQ : 0 ≤ Q :=
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ht.le) _
  have hc : 0 ≤ c := (lt_min hc₁ hc₂).le
  have hcl : c ≤ c₁ := min_le_left _ _
  have hcu : c ≤ c₂ := min_le_right _ _
  have hCl : C₁ ≤ C := le_max_left _ _
  have hCu : C₂ ≤ C := le_max_right _ _
  change c*F*Real.exp (-C*Q) ≤ _ ∧ _ ≤ C*F*Real.exp (-c*Q)
  refine ⟨le_trans ?_ (hlower t ht x y),le_trans (hupper t ht x y) ?_⟩
  · have hExp : Real.exp (-C*Q) ≤ Real.exp (-C₁*Q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hCl) hQ)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcl hF) hExp
      (Real.exp_pos _).le (mul_nonneg hc₁.le hF)
  · have hExp : Real.exp (-c₂*Q) ≤ Real.exp (-c*Q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcu) hQ)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCu hF) hExp
      (Real.exp_pos _).le (mul_nonneg (hC₁.le.trans hCl) hF)

end BCCK.GasketCanonicalWalkDimension
