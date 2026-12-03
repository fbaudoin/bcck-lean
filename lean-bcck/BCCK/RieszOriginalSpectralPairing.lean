module

public import BCCK.RieszOriginalInverseTests

/-! # Exact original spectral inverse Sobolev pairing on bounded integrable tests

The genuinely constructed common spectral inverse and the literal original spatial
Riesz transform have the same pairing. This closes the analytic positive-order
spectral/covariance agreement on the full original L¹∩L∞ test class.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.RieszOriginalSpectralPairing
open HeatResolventComplexification RieszOriginalInverseTests

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)



/-- Original inverse vectors have the exact absolutely convergent G_(2γ) Sobolev pairing. -/
theorem inner_inverse (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f g : X → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfb : MemLp f ∞ μ) (hgb : MemLp g ∞ μ) :
    ∃ hdf : ofReal μ (vector μ f hf hfb) ∈
        SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      ∃ hdg : ofReal μ (vector μ g hg hgb) ∈
          SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
        Integrable (fun q : X × X ↦ f q.1 * g q.2 *
          (RieszKernel.kernel (2 * γ) p q.1 q.2).toReal) (μ.prod μ) ∧
        inner ℝ
          (realPart μ (SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
            ⟨ofReal μ (vector μ f hf hfb), hdf⟩))
          (realPart μ (SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
            ⟨ofReal μ (vector μ g hg hgb), hdg⟩)) =
              ∫ y, ∫ z, f y * g z * (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ := by
  obtain ⟨hdf, hfeq⟩ := inverse_eq_transform
    μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hfm hf hfb
  obtain ⟨hdg, hgeq⟩ := inverse_eq_transform
    μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr g hgm hg hgb
  refine ⟨hdf, hdg, ?_, ?_⟩
  · exact RieszSobolev.integrable_covariance μ γ p hp hγ hn hsym hCK
      (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hfm hf hfb)
      (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr g hgm hg hgb)
  · rw [hfeq, hgeq, HeatResolventComplexification.realPart_ofReal,
      HeatResolventComplexification.realPart_ofReal]
    exact RieszSobolev.inner_transform μ γ p hp hγ hn hsym hCK
      (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hfm hf hfb)
      (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr g hgm hg hgb)

end BCCK.RieszOriginalSpectralPairing
