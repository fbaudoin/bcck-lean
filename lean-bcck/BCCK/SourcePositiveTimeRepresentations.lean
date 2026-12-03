module
public import BCCK.SourceHeatKernelProperties

/-! # The original operators and path laws under positive-time kernel extension -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.SourcePositiveTimeRepresentations

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)

local notation "p₀" => PositiveTimeHeat.zeroExtend p

/-- Positive-time extension preserves the actual starting laws, filtration,
path coordinates, and the finite stopping-time density formula. -/
def transition (d : SourceHeatKernelProperties.TransitionData μ p Ω) :
    SourceHeatKernelProperties.TransitionData μ p₀ Ω where
  law := d.law
  probability := d.probability
  path := d.path
  measurable_path := d.measurable_path
  filtration := d.filtration
  density t ht x A hA := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr ht)] using
      d.density t ht x A hA
  strong x τ hτ t ht A hA := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr ht)] using
      d.strong x τ hτ t ht A hA

end BCCK.SourcePositiveTimeRepresentations
