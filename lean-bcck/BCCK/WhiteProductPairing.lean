module

public import BCCK.WhiteProductNoise

/-! # Literal source alpha-zero product Hilbert pairing

The canonical product-space realization has the exact time-then-space pairing
in eq:H0-inner-product for all original product-L² fields.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.WhiteProductPairing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Source H0 pairing on all original scalar product-L² fields, with actual Fubini justification. -/
theorem inner_eq_double (F G : WhiteProductNoise.Space μ) :
    inner ℝ F G = ∫ t in Ioi (0 : ℝ), ∫ x, F (t, x) * G (t, x) ∂μ := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  have : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact integral_prod _ (PAM.L2Pairing.integrable_mul F G)

/-- The original nested H0 inner product is exactly the source pairing of its canonical joint fields. -/
theorem inner_equivalence (f g : WhiteNoiseSpace.Space μ) :
    inner ℝ f g = ∫ t in Ioi (0 : ℝ), ∫ x,
      WhiteProductNoise.equivalence μ f (t, x) *
      WhiteProductNoise.equivalence μ g (t, x) ∂μ := by
  rw [← (WhiteProductNoise.equivalence μ).inner_map_map f g, inner_eq_double]

/-- Every product-indexed white covariance has exactly the source nested integral normalization. -/
theorem noise_pairing {ι : Type*} (b : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
    (F G : WhiteProductNoise.Space μ) :
    (∫ ω, WhiteProductNoise.noise μ b F ω * WhiteProductNoise.noise μ b G ω
      ∂IsonormalConstruction.law ι) =
      ∫ t in Ioi (0 : ℝ), ∫ x, F (t, x) * G (t, x) ∂μ := by
  rw [← inner_eq_double, PAM.L2Pairing.inner_eq_integral_mul,
    WhiteProductNoise.noise_pairing]

end BCCK.WhiteProductPairing
