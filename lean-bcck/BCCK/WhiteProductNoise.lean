module

public import BCCK.WhiteNoiseSpace
public import BCCK.NestedL2Equivalence

/-! # White noise on actual scalar time-space L²

The alpha-zero temporal Hilbert space is canonically equivalent to original
scalar product L². Transport of the constructed Gaussian field preserves its
literal product-integral covariance. No positive-order kernel is used.
-/

@[expose] public section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.WhiteProductNoise
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Original positive-time by original-space scalar L². -/
abbrev Space := Lp ℝ 2 (TemporalNoise.timeMeasure.prod μ)

/-- Canonical onto identification of the actual white temporal and scalar product spaces. -/
def equivalence : WhiteNoiseSpace.Space μ ≃ₗᵢ[ℝ] Space μ := by
  have : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact NestedL2Equivalence.equivalence TemporalNoise.timeMeasure μ

/-- The identification retains the actual original elementary scalar fields. -/
theorem equivalence_elementary (f : Lp.simpleFunc (Lp ℝ 2 μ) 2 TemporalNoise.timeMeasure) :
    equivalence μ (f : WhiteNoiseSpace.Space μ) =
      NestedL2Embedding.elementary TemporalNoise.timeMeasure μ f := by
  have : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact NestedL2Equivalence.equivalence_elementary TemporalNoise.timeMeasure μ f

variable {ι : Type*} (b : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- Actual previously constructed white noise, now indexed by all original product-L² fields. -/
def noise (F : Space μ) : Lp ℝ 2 (IsonormalConstruction.law ι) :=
  TemporalNoise.noise b ((equivalence μ).symm F)

/-- Product-space indexing agrees with the original nested white-noise construction. -/
theorem noise_equivalence (f : WhiteNoiseSpace.Space μ) :
    noise μ b (equivalence μ f) = TemporalNoise.noise b f := by
  simp only [noise, LinearIsometryEquiv.symm_apply_apply]

/-- Literal product-integral covariance of all actual scalar time-space L² tests. -/
theorem noise_pairing (F G : Space μ) :
    (∫ ω, noise μ b F ω * noise μ b G ω ∂IsonormalConstruction.law ι) =
      ∫ p, F p * G p ∂TemporalNoise.timeMeasure.prod μ := by
  change (∫ ω, TemporalNoise.noise b ((equivalence μ).symm F) ω *
    TemporalNoise.noise b ((equivalence μ).symm G) ω ∂IsonormalConstruction.law ι) = _
  rw [show (∫ ω, TemporalNoise.noise b ((equivalence μ).symm F) ω *
      TemporalNoise.noise b ((equivalence μ).symm G) ω ∂IsonormalConstruction.law ι) =
      inner ℝ ((equivalence μ).symm F) ((equivalence μ).symm G) from
      IsonormalConstruction.covariance_realization b _ _,
    (equivalence μ).symm.inner_map_map, PAM.L2Pairing.inner_eq_integral_mul]

/-- Product-indexed white noise is centered under the actual constructed law. -/
theorem noise_mean (F : Space μ) :
    (∫ ω, noise μ b F ω ∂IsonormalConstruction.law ι) = 0 :=
  IsonormalConstruction.mean_realization b ((equivalence μ).symm F)

/-- Its genuine centered covariance is the literal original product-L² pairing. -/
theorem noise_covariance (F G : Space μ) :
    covariance (noise μ b F : IsonormalConstruction.Sample ι → ℝ)
      (noise μ b G : IsonormalConstruction.Sample ι → ℝ) (IsonormalConstruction.law ι) =
      ∫ p, F p * G p ∂TemporalNoise.timeMeasure.prod μ := by
  rw [covariance_eq_sub (Lp.memLp (noise μ b F)) (Lp.memLp (noise μ b G))]
  change (∫ ω, noise μ b F ω * noise μ b G ω ∂IsonormalConstruction.law ι) -
    (∫ ω, noise μ b F ω ∂IsonormalConstruction.law ι) *
    (∫ ω, noise μ b G ω ∂IsonormalConstruction.law ι) = _
  rw [noise_mean, zero_mul, sub_zero, noise_pairing]

/-- All finite-dimensional laws remain jointly Gaussian under actual canonical reindexing. -/
theorem isGaussianProcess : IsGaussianProcess
    (fun F : Space μ ↦ (noise μ b F : IsonormalConstruction.Sample ι → ℝ))
    (IsonormalConstruction.law ι) := by
  exact (IsonormalConstruction.jointly_gaussian_realization b).comp_right (equivalence μ).symm

end BCCK.WhiteProductNoise
