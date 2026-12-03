module
public import BCCK.EuclideanSourceGeometry
public import BCCK.EuclideanGaussianHeatBounds
public import BCCK.HeatTransitionContinuity

/-! # The literal Euclidean kernel in the original transition interface -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.EuclideanGaussianSource

open EuclideanGaussianHeat
/-- The Euclidean heat kernel extended by zero outside its positive-time domain. -/
def sourceKernel (n : ℕ) : ℝ → Space n → Space n → ℝ :=
  PositiveTimeHeat.zeroExtend (@kernel n)

theorem properties (n : ℕ) :
    SourceHeatKernelProperties.Properties (volume : Measure (Space n)) (sourceKernel n) where
  measurable := PositiveTimeHeat.measurable kernel (continuousOn_kernel n)
  nonneg t ht x y := by
    simpa only [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht] using (positive t ht x y).le
  symmetric := PositiveTimeHeat.symmetric kernel symmetric
  mass t ht x := by
    simpa only [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht] using row_mass t ht x
  chapman := PositiveTimeHeat.chapmanKolmogorov volume kernel
    (fun s hs t ht x y ↦ chapman s t hs ht x y)

end BCCK.EuclideanGaussianSource
