module

public import BCCK.RieszTemporalRealization
public import BCCK.AdmissibleJointCorrespondence

/-! # Source temporal covariance-completion identities for positive Riesz order

The source Sobolev space is defined as the full covariance-null completion.
Its extended transform is the constructed J. Agreement on L¹∩L∞ with the
original generator's spectral inverse remains a separate clause.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszTemporalCorrespondence
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

/-- Actual temporal L² of the source-defined positive-order covariance completion. -/
abbrev Space := TemporalNoise.Space
  (AdmissibleJointFields.Hilbert μ (RieszKernel.measurable γ p hp))

/-- Source temporal pairing as the time integral of the actual completed spatial pairing. -/
theorem inner_time (f g : Space μ γ p hp) :
    inner ℝ f g = ∫ t in Ioi (0 : ℝ), inner ℝ (f t) (g t) :=
  TemporalNoise.inner_eq_timeIntegral f g

/-- The extended transform in the source definition gives its exact temporal original-L² pairing. -/
theorem inner_time_transform (f g : Space μ γ p hp) :
    inner ℝ f g = ∫ t in Ioi (0 : ℝ),
      inner ℝ (AdmissibleJointFields.spatial μ (RieszKernel.measurable γ p hp) (f t))
        (AdmissibleJointFields.spatial μ (RieszKernel.measurable γ p hp) (g t)) := by
  rw [inner_time]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t ↦ (AdmissibleJointFields.spatial μ (RieszKernel.measurable γ p hp)).inner_map_map (f t) (g t) |>.symm)

/-- A joint scalar test represents exactly its original a.e. spatial covariance classes. -/
abbrev Realizes (Φ : ℝ × X → ℝ) (f : Space μ γ p hp) :=
  AdmissibleJointCorrespondence.Realizes TemporalNoise.timeMeasure μ
    (RieszKernel.measurable γ p hp) Φ f

variable (hγ : 0 < γ)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hγ hn hsym hCK

/-- The exact source positive-order temporal G_(2γ) covariance for every represented H-class.
No integrated absolute energy in time or stronger temporal test restriction is imposed. -/
theorem inner_kernel {Φ Ψ : ℝ × X → ℝ} {f g : Space μ γ p hp}
    (hf : Realizes μ γ p hp Φ f) (hg : Realizes μ γ p hp Ψ g) :
    inner ℝ f g = ∫ t in Ioi (0 : ℝ), ∫ y, ∫ z, Φ (t, y) * Ψ (t, z) *
      (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ ∂volume := by
  rw [inner_time]
  apply integral_congr_ae
  filter_upwards [hf, hg] with t hft hgt
  obtain ⟨hfa, hefa⟩ := hft
  obtain ⟨hga, hega⟩ := hgt
  rw [hefa, hega, SobolevCompletion.inner_embed]
  have he := CovariancePairing.inner_transform μ (RieszKernel.measurable γ p hp)
    ⟨fun x ↦ Φ (t, x), hfa⟩ ⟨fun x ↦ Ψ (t, x), hga⟩
  simpa only [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK] using he

end BCCK.RieszTemporalCorrespondence
