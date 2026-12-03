module

public import BCCK.WhiteHeatSmoothing
public import BCCK.RieszHeatSmoothing
public import BCCK.IsonormalData

/-! # Source spatially heat-smoothed Gaussian observations -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

namespace BCCK.SourceHeatSmoothedNoise

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  {P : Measure Ω}

/-- Evaluate the original white noise on the spatially heat-smoothed test. -/
def white (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (ε : ℝ≥0) (f : WhiteNoiseSpace.Space μ) :
    Ω → ℝ := D.W (WhiteHeatSmoothing.temporal μ p s ε f)

/-- The supplied white heat acts on the spatial section at almost every positive time. -/
theorem white_sections (ε : ℝ≥0) (f : WhiteNoiseSpace.Space μ) :
    WhiteHeatSmoothing.temporal μ p s ε f =ᵐ[TemporalNoise.timeMeasure]
      fun t ↦ s.operator ε (f t) :=
  WhiteHeatSmoothing.temporal_ae μ p s ε f

theorem white_gaussian (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (ε : ℝ≥0) :
    IsGaussianProcess (white μ p s D ε) P :=
  D.gaussian.comp_right (WhiteHeatSmoothing.temporal μ p s ε)

variable [SFinite μ] (γ : ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu

/-- Evaluate the original colored noise on the genuine completed Riesz heat test. -/
def colored (D : IsonormalData.Data H Ω P) (ε : ℝ≥0) (f : TemporalNoise.Space H) :
    Ω → ℝ := D.W (RieszHeatSmoothing.temporal μ γ p k r C hu ε f)

/-- At almost every original positive time, only the completed spatial section is smoothed. -/
theorem colored_sections (ε : ℝ≥0) (f : TemporalNoise.Space H) :
    RieszHeatSmoothing.temporal μ γ p k r C hu ε f =ᵐ[TemporalNoise.timeMeasure]
      fun t ↦ S ε (f t) :=
  TemporalContractionLift.operator_ae (S ε) f

theorem colored_gaussian (D : IsonormalData.Data H Ω P) (ε : ℝ≥0) :
    IsGaussianProcess (colored μ p γ k r C hu D ε) P :=
  D.gaussian.comp_right (RieszHeatSmoothing.temporal μ γ p k r C hu ε)

end BCCK.SourceHeatSmoothedNoise
