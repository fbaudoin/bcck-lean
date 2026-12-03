module
public import BCCK.GasketCanonicalHeat
public import BCCK.GasketHeatPointwiseUpper

/-! # Averaged-to-pointwise upper estimate for the canonical normalized gasket kernel -/

@[expose] public section
open scoped BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalPointwiseUpper
open GasketDilationSpace GasketIntrinsicMetric GasketDimensions
open GasketHeatPointwiseUpper

/-- An estimate for the two-ball averages gives the source pointwise upper bound
for the canonical normalized gasket kernel. -/
theorem subgaussian_upper_of_averaged
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (havg : ∀ t > 0, ∀ x y : Space, ∀ r > 0, r ≤ distance x y/4 →
      normalizedAverage GasketCanonicalSemigroup.semigroup t x y r ≤
        A*Real.exp (-c*travelExponent t x y)) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ t > 0, ∀ x y : Space,
      GasketCanonicalHeat.kernel t x y ≤
        C*t^(-(hausdorff/walk))*Real.exp (-a*((distance x y)^walk/t)^(1/(walk-1))) := by
  simpa only [neg_div,travelExponent] using
    GasketHeatPointwiseUpper.subgaussian_upper_of_averaged
      GasketCanonicalSemigroup.semigroup A c hA hc havg

end BCCK.GasketCanonicalPointwiseUpper
