module
public import BCCK.GasketCanonicalSolutionDilation
public import BCCK.WhiteMildWellposedness
public import BCCK.ColoredCompetitorConstruction

/-! # Genuine canonical gasket fields in the original mild classes -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalMildSolution
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketCanonicalSolutionDilation

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

/-- The exact canonical white chaos field in the unrestricted source mild class. -/
def whiteSolution (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    WhiteMildCompetitor.Solution μ p (heat).measurable D basis f β :=
  WhiteMildWellposedness.constructed μ p (heat).measurable (heat).nonneg (heat).mass
    (heat).symmetric (heat).chapman exponent heatConstant (fun t ht x ↦ upper t ht x x)
    exponent_lt_one heatConstant_pos.le β f hf hfb D basis

/-- The original white solution is the joint field used for dilation and regularity. -/
theorem white_value (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (t : ℝ≥0) (x : Space) (ω : Ω) :
    (whiteSolution β f hf hfb D basis).value ((t,x),ω) = white D basis β f hf hfb ((t,x),ω) := rfl

/-- Uniqueness at every fixed terminal point in the unrestricted source white class. -/
theorem white_unique (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
    (v : WhiteMildCompetitor.Solution μ p (heat).measurable D basis f β) (t : ℝ≥0) (x : Space) :
    (fun ω ↦ v.value ((t,x),ω)) =ᵐ[P] fun ω ↦ white D basis β f hf hfb ((t,x),ω) :=
  WhiteMildChaosCoefficients.unique μ p (heat).measurable (heat).nonneg (heat).mass
    (heat).symmetric (heat).chapman exponent heatConstant (fun s hs y ↦ upper s hs y y)
    exponent_lt_one heatConstant_pos.le β f hf hfb D basis v (whiteSolution β f hf hfb D basis) t x

/-- The genuine canonical colored field in the original signed mild class. -/
def coloredSolution (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable))) :
    ColoredMildCompetitor.Solution μ p (heat).measurable α D basis f β :=
  ColoredCompetitorConstruction.constructed μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis

/-- The canonical colored field in the mild class is exactly the field in the scaling law. -/
theorem colored_value (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))
    (t : ℝ≥0) (x : Space) (ω : Ω) :
    (coloredSolution β f hf hfb α hα ha D basis).value ((t,x),ω) =
      colored α D basis hα ha β f hf hfb ((t,x),ω) := rfl

end BCCK.GasketCanonicalMildSolution
