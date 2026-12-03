module

public import BCCK.SourceHeatSmoothedNoise
public import BCCK.ChronologicalSpatialContraction

/-! # Same original white and colored regularized noise on temporal intervals -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.SourceHeatSmoothedNoise

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (s : SourceHeatKernelProperties.SemigroupData μ p)
  {P : Measure Ω}

/-- A regularized white increment is the original increment at the smoothed spatial test. -/
theorem white_interval (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (ε a b : ℝ≥0)
    (v : Lp ℝ 2 μ) :
    white μ p s D ε (ElementaryTemporalIntegral.interval a b v) =
      D.W (ElementaryTemporalIntegral.interval a b (s.operator ε v)) := by
  unfold white WhiteHeatSmoothing.temporal
  rw [ChronologicalSpatialContraction.interval]

variable [SFinite μ] (γ : ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu

/-- A regularized colored increment applies the original given noise on the same
time interval after applying the actual spatial heat to its test. -/
theorem colored_interval (D : IsonormalData.Data H Ω P) (ε a b : ℝ≥0) (v : H) :
    colored μ p γ k r C hu D ε (ElementaryTemporalIntegral.interval a b v) =
      D.W (ElementaryTemporalIntegral.interval a b (S ε v)) := by
  unfold colored RieszHeatSmoothing.temporal
  rw [ChronologicalSpatialContraction.interval]

end BCCK.SourceHeatSmoothedNoise
