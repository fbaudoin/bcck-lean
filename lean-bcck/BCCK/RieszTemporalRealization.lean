module

public import BCCK.HilbertFieldRealization
public import BCCK.RieszSobolev
public import BCCK.TemporalNoise

/-! # Actual joint L² images of temporal Riesz covariance-completion fields

This instantiates the temporal scalar realization with the full singular test
completion's actual signed-transform isometry. Agreement of this covariance
completion with the original source spectral Sobolev space remains separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszTemporalRealization
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

/-- Temporal fields valued in the actual full-test covariance-null completion. -/
abbrev Space := TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)

/-- Genuine scalar product-L² realization of all fields valued in the singular completion. -/
def realization : Space μ γ p hp →ₗᵢ[ℝ] Lp ℝ 2 (TemporalNoise.timeMeasure.prod μ) := by
  have : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact HilbertFieldRealization.product TemporalNoise.timeMeasure μ
    (RieszSobolev.realization μ γ p hp)

/-- The actual product representatives are jointly measurable on original time-space. -/
theorem measurable_realization (f : Space μ γ p hp) :
    Measurable (realization μ γ p hp f : ℝ × X → ℝ) :=
  (Lp.stronglyMeasurable (realization μ γ p hp f)).measurable

/-- Exact time-then-space pairing of all actual temporal covariance-completion fields. -/
theorem inner_realization (f g : Space μ γ p hp) :
    inner ℝ f g = ∫ t in Ioi (0 : ℝ), ∫ x,
      realization μ γ p hp f (t, x) * realization μ γ p hp g (t, x) ∂μ := by
  have : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact HilbertFieldRealization.inner_eq_double TemporalNoise.timeMeasure μ
    (RieszSobolev.realization μ γ p hp) f g

/-- Exact physical scalar squared energy on the original time-space measure. -/
theorem energy_realization (f : Space μ γ p hp) :
    (∫ q, realization μ γ p hp f q ^ 2 ∂TemporalNoise.timeMeasure.prod μ) =
      ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 := by
  have : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact HilbertFieldRealization.norm_product_sq TemporalNoise.timeMeasure μ
    (RieszSobolev.realization μ γ p hp) f

/-- The realized physical image is closed because the actual covariance completion is complete. -/
theorem isClosed_range : IsClosed (Set.range (realization μ γ p hp)) :=
  (realization μ γ p hp).isometry.isUniformInducing.isComplete_range.isClosed

end BCCK.RieszTemporalRealization
