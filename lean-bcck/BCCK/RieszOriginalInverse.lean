module

public import BCCK.RieszSignedTime
public import BCCK.HeatWeightedPairing

/-! # Actual signed spatial Riesz transform equals the common spectral inverse

The equality uses genuine original spatial L² pairings, absolute scalar product
Fubini and the actual Bochner Gamma formula. No bounded point evaluation on L²
or global time/spatial L¹ heat mass is assumed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.RieszOriginalInverse
open HeatResolventComplexification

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

/-- Every original bounded integrable L² class gives an actual full Riesz test. -/
def test (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (hb : MemLp (f : X → ℝ) ∞ μ) :
    RieszSobolev.TestSpace μ γ p hp :=
  ⟨(f : X → ℝ), RieszBoundedTests.mem_testSpace μ p hp hn hmass r C hu γ hγ
    (by linarith) hsym hCK (Lp.stronglyMeasurable f).measurable hf hb⟩

include hc in
/-- The literal signed spatial Riesz transform is the actual original real Bochner Gamma vector. -/
theorem transform_eq_gamma (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (hb : MemLp (f : X → ℝ) ∞ μ) :
    RieszSobolev.transform μ γ p hp (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hf hb) =
      (Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ),
        OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f t := by
  have hw := OriginalInverseReal.weightedHeat_integrable μ p hp hn hmass hsym r C hu hc γ f
    (HeatL1Gamma.norm_time_integrable μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hf)
  have hrep := RieszSobolev.transform_ae_eq μ γ p hp
    (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hf hb)
  apply ext_inner_left ℝ
  intro g
  rw [inner_smul_right,
    HeatWeightedPairing.inner_integral μ p hp hn hmass hsym r C hu γ f g hw,
    PAM.L2Pairing.inner_eq_integral_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hrep] with x hx
  rw [hx]
  change g x * (∫ y, (RieszKernel.kernel γ p x y).toReal * f y ∂μ) = _
  rw [RieszSignedTime.potential_eq_time μ p hp hn hmass r C hu γ hγ
    (by linarith) (Lp.stronglyMeasurable f).measurable hf hb x]
  dsimp only [HeatWeightedPairing.density]
  ring

/-- The common original complex spectral inverse agrees with the literal real spatial Riesz J. -/
theorem inverse_eq_transform (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (hb : MemLp (f : X → ℝ) ∞ μ) :
    ∃ hd : ofReal μ f ∈ SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ ⟨ofReal μ f, hd⟩ =
        ofReal μ (RieszSobolev.transform μ γ p hp
          (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hf hb)) := by
  obtain ⟨hd, heq⟩ := HeatL1Gamma.original_L1_mem_domain_and_gamma
    μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hf
  refine ⟨hd, heq.trans ?_⟩
  exact congrArg (ofReal μ)
    (transform_eq_gamma μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hf hb).symm

end BCCK.RieszOriginalInverse
