module

public import BCCK.TemporalNoise
public import BCCK.AhlforsSeparability

/-! # The separate white-noise spatial and temporal spaces

At alpha zero the source uses real L² and the diagonal covariance measure,
not an order-zero Riesz kernel. The construction of this Gaussian noise does
not assert SPDE admissibility; the source's recurrent dimension restriction
for white-noise solutions remains a separate analytic condition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

noncomputable section

namespace BCCK.WhiteNoiseSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Source spatial white-noise Hilbert space, with its original measure. -/
abbrev Spatial := Lp ℝ 2 μ

/-- White spatial covariance is the genuine diagonal measure. -/
def diagonalMeasure : Measure (X × X) := μ.map (fun x ↦ (x, x))

/-- Integration against the white covariance is exactly the source L² pairing. -/
theorem diagonal_pairing (f g : Spatial μ) :
    (∫ z : X × X, f z.1 * g z.2 ∂diagonalMeasure μ) = inner ℝ f g := by
  have hd : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hm : Measurable (fun z : X × X ↦ f z.1 * g z.2) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  rw [diagonalMeasure, integral_map hd.aemeasurable hm.aestronglyMeasurable,
    PAM.L2Pairing.inner_eq_integral_mul]

/-- The alpha-zero temporal Hilbert space, without identifying it with a singular kernel. -/
abbrev Space := TemporalNoise.Space (Spatial μ)

variable {ι : Type*} (b : HilbertBasis ι ℝ (Space μ))

/-- The actual white noise has the literal time/space double-integral covariance. -/
theorem noise_pairing (f g : Space μ) :
    (∫ ω, TemporalNoise.noise b f ω * TemporalNoise.noise b g ω
      ∂IsonormalConstruction.law ι) =
      ∫ t in Ioi (0 : ℝ), ∫ x, (f t) x * (g t) x ∂μ := by
  rw [TemporalNoise.noise_pairing]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  exact PAM.L2Pairing.inner_eq_integral_mul (f t) (g t)

/-- Actual Ahlfors/Borel geometry supplies a countably realized complete-space white noise. -/
theorem exists_of_ahlfors [MetricSpace X] [BorelSpace X] (o : X) (dh c C : ℝ)
    (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * r ^ dh) ≤ μ (Metric.ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    ∃ (s : Set (Space μ)) (_ : Countable s) (b : HilbertBasis s ℝ (Space μ)),
      IsGaussianProcess (fun f : Space μ ↦ (IsonormalConstruction.realization b f :
        IsonormalConstruction.Sample s → ℝ)) (IsonormalConstruction.law s) := by
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh C hupper
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlower hupper
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SeparableSpace (Spatial μ) := inferInstance
  exact TemporalNoise.exists_countable_noise (H := Spatial μ)

end BCCK.WhiteNoiseSpace
