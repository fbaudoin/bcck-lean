module
public import BCCK.GasketCanonicalSolutionDilation

/-! # Countable colored Gaussian noise on the original normalized gasket -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalColoredNoise
open GasketDilationSpace GasketNormalizedMeasure

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

/-- The original positive-order gasket completion gives the countable Gaussian
construction with its literal temporal covariance. -/
theorem exists_colored (α : ℝ) :
    let H := RieszSobolev.Sobolev normalized α p (heat).measurable
    ∃ (s : Set (TemporalNoise.Space H)) (_ : Countable s)
        (b : HilbertBasis s ℝ (TemporalNoise.Space H)),
      IsGaussianProcess (fun f : TemporalNoise.Space H ↦
        (IsonormalConstruction.realization b f : IsonormalConstruction.Sample s → ℝ))
        (IsonormalConstruction.law s) ∧
      ∀ f g : TemporalNoise.Space H,
        (∫ ω, TemporalNoise.noise b f ω * TemporalNoise.noise b g ω ∂IsonormalConstruction.law s) =
          ∫ t in Ioi (0 : ℝ), inner ℝ (f t) (g t) := by
  let H := RieszSobolev.Sobolev normalized α p (heat).measurable
  have : SeparableSpace H := RieszSobolev.sobolevSeparable normalized α p (heat).measurable
  obtain ⟨s,hs,b,hg⟩ := TemporalNoise.exists_countable_noise (H := H)
  exact ⟨s,hs,b,hg,TemporalNoise.noise_pairing b⟩

end BCCK.GasketCanonicalColoredNoise
