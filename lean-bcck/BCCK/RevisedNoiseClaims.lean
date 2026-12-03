module

public import BCCK.RieszTemporalCorrespondence
public import BCCK.RieszSobolev
public import BCCK.GivenGaussianPositivity

/-! # Integrability of the represented temporal covariance and Gaussian positivity -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal

namespace BCCK.RieszTemporalCorrespondence

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hγ : 0 < γ) (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)

include hγ hn hsym hCK in
/-- The spatial covariance is absolutely integrable almost everywhere in time, and
the resulting spatial pairing is integrable over positive time. -/
theorem integrable_kernel_pairing {Φ Ψ : ℝ × X → ℝ} {f g : Space μ γ p hp}
    (hf : Realizes μ γ p hp Φ f) (hg : Realizes μ γ p hp Ψ g) :
    (∀ᵐ t ∂TemporalNoise.timeMeasure, Integrable (fun q : X × X ↦ Φ (t, q.1) * Ψ (t, q.2) *
      (RieszKernel.kernel (2 * γ) p q.1 q.2).toReal) (μ.prod μ)) ∧
    Integrable (fun t ↦ ∫ y, ∫ z, Φ (t, y) * Ψ (t, z) *
      (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ) TemporalNoise.timeMeasure := by
  constructor
  · filter_upwards [hf, hg] with t hft hgt
    exact RieszSobolev.integrable_covariance μ γ p hp hγ hn hsym hCK
      ⟨fun y ↦ Φ (t, y), hft.choose⟩ ⟨fun y ↦ Ψ (t, y), hgt.choose⟩
  · refine (L2.integrable_inner (𝕜 := ℝ) f g).congr ?_
    filter_upwards [hf, hg] with t hft hgt
    obtain ⟨hfa, hefa⟩ := hft
    obtain ⟨hga, hega⟩ := hgt
    rw [hefa, hega, SobolevCompletion.inner_embed]
    have he := CovariancePairing.inner_transform μ (RieszKernel.measurable γ p hp)
      ⟨fun y ↦ Φ (t, y), hfa⟩ ⟨fun y ↦ Ψ (t, y), hga⟩
    simpa only [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK] using he

end BCCK.RieszTemporalCorrespondence

namespace BCCK.GivenGaussianPositivity

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

include basis in
/-- Positive-time Ornstein–Uhlenbeck damping of a nonnegative noise-measurable
class of strictly positive mean is almost surely strictly positive. -/
theorem damping_pos_of_integral_pos (s : ℝ≥0) (hs : 0 < s)
    (F : FiniteWienerPolynomials.NoiseL2 D) (hn : 0 ≤ᵐ[P] (F.val : Ω → ℝ))
    (hmean : 0 < ∫ ω, F.val ω ∂P) :
    ∀ᵐ ω ∂P, 0 < PAM.WienerDamping.damping (HilbertNoisePresentation.unitMass (H := H))
      D.indexedNoise s F.val ω := by
  apply damping_pos D basis s hs F hn
  intro hzero
  have hval : F.val = 0 := congrArg Subtype.val hzero
  have hae : (F.val : Ω → ℝ) =ᵐ[P] 0 := hval ▸ Lp.coeFn_zero _ _ _
  rw [integral_congr_ae hae] at hmean
  simp only [Pi.zero_apply, integral_zero] at hmean
  exact (lt_irrefl 0) hmean

end BCCK.GivenGaussianPositivity
