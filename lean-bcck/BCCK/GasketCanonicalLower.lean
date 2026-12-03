module
public import BCCK.GasketCanonicalHeat
public import BCCK.GasketHeatSubGaussianLower

/-! # The unconditional sub-Gaussian lower bound for the canonical gasket kernel -/

@[expose] public section
open scoped BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalLower
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric

theorem subgaussian_lower :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x y : Space,
      c * t^(-(hausdorff/walk)) * Real.exp (-C*((distance x y)^walk/t)^(1/(walk-1))) ≤
        GasketCanonicalHeat.kernel t x y :=
  GasketHeatSubGaussianLower.subgaussian_lower GasketCanonicalSemigroup.semigroup

end BCCK.GasketCanonicalLower
