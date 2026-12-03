module
public import BCCK.GasketEuclideanHeatBounds
public import BCCK.WhiteNoiseSpace

/-! # Actual countably realized white noise on the normalized infinite gasket -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalWhiteNoise
open GasketDilationSpace GasketNormalizedMeasure GasketDimensions

/-- The original gasket has a complete-space isonormal white noise with the exact
spatial L² covariance and the original positive-time integral. -/
theorem exists_white :
    ∃ (s : Set (WhiteNoiseSpace.Space normalized)) (_ : Countable s)
        (b : HilbertBasis s ℝ (WhiteNoiseSpace.Space normalized)),
      IsGaussianProcess (fun f : WhiteNoiseSpace.Space normalized ↦
        (IsonormalConstruction.realization b f : IsonormalConstruction.Sample s → ℝ))
          (IsonormalConstruction.law s) ∧
      ∀ f g : WhiteNoiseSpace.Space normalized,
        (∫ ω, TemporalNoise.noise b f ω * TemporalNoise.noise b g ω ∂IsonormalConstruction.law s) =
          ∫ t in Ioi (0:ℝ), ∫ x, (f t) x * (g t) x ∂normalized := by
  obtain ⟨a,b,ha,_,h⟩ := GasketEuclideanHeatBounds.ahlfors
  obtain ⟨s,hs,e,he⟩ := WhiteNoiseSpace.exists_of_ahlfors normalized GasketInfinitePaths.zero
    hausdorff a b ha (fun x r hr ↦ (h x r hr).1) (fun x r hr ↦ (h x r hr).2)
  exact ⟨s,hs,e,he,WhiteNoiseSpace.noise_pairing normalized e⟩

end BCCK.GasketCanonicalWhiteNoise
