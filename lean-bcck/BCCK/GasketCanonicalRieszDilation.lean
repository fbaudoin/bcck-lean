module
public import BCCK.GasketCanonicalSolutionDilation
public import BCCK.GasketCanonicalWalkDimension
public import BCCK.HeatDilationRiesz
public import BCCK.HeatChainDilation

/-! # The actual gasket covariance and the deterministic term under dilation -/

@[expose] public section
open Function MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalRieszDilation
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric GasketNormalizedMeasure
open GasketCanonicalSolutionDilation
open GasketConditionalSolutionDilation (timeScale massScale mass_pos)

local notation "p" => GasketCanonicalHeat.kernel

/-- The literal Gamma-normalized covariance under every integer dilation.
The formula also keeps infinite values on the diagonal. -/
theorem covariance (n : ℤ) (α : ℝ) (x y : Space) :
    RieszKernel.kernel (2*α) p (dilation n x) (dilation n y) =
      ENNReal.ofReal ((5:ℝ)^(2*α*n)*(3:ℝ)^(-n))*RieszKernel.kernel (2*α) p x y :=
  HeatDilationRiesz.gasket_covariance p GasketCanonicalHeat.measurable_kernel n (dilation n)
    (dilation n).measurable (GasketCanonicalHeat.dilation_identity n) α x y

/-- The off-diagonal original Riesz covariance has the source exponent for the
literal intrinsic metric and every admissible positive color. -/
theorem covariance_two_sided (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : Space, x ≠ y →
      ENNReal.ofReal (a*(distance x y)^(2*α*walk-hausdorff)) ≤ RieszKernel.kernel (2*α) p x y ∧
      RieszKernel.kernel (2*α) p x y ≤ ENNReal.ofReal (b*(distance x y)^(2*α*walk-hausdorff)) := by
  obtain ⟨_,hw,c,C,hc,hC,h⟩ := GasketCanonicalWalkDimension.walk_dimension
  exact @RieszKernel.two_sided Space inferInstance GasketIntrinsicMetric.metric p GasketCanonicalHeat.measurable_kernel hausdorff walk (2*α)
    c C (one_lt_two.trans_le hw) (by positivity) (color_range α ha).1 hc hC
    (fun t ht x y ↦ by simpa only [neg_div,mul_assoc,neg_mul, GasketIntrinsicMetric.metric_dist, GasketIntrinsicMetric.distance] using (h t ht x y).1)
    (fun t ht x y ↦ by simpa only [neg_div,mul_assoc,neg_mul, GasketIntrinsicMetric.metric_dist, GasketIntrinsicMetric.distance] using (h t ht x y).2)

/-- The actual canonical deterministic initial term at positive time has the
literal spatial pullback of the original initial representative. -/
theorem initial (n : ℤ) (f : Space → ℝ) (t : ℝ) (ht : 0 < t) (x : Space) :
    HeatInitialProfile.value normalized p f (timeScale n*t) (dilation n x) =
    HeatInitialProfile.value normalized p (f ∘ dilation n) t x :=
  HeatChainDilation.initial normalized (dilation n) (timeScale n) (massScale n)
    (zpow_pos (by norm_num) _) (mass_pos n) (mass_dilation n) p (heat_dilation n) f t ht x

end BCCK.GasketCanonicalRieszDilation
