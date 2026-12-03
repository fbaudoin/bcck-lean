module

public import BCCK.RieszOriginalInverse
public import BCCK.BoundedTests

/-! # Literal bounded integrable source functions in the original Riesz representation

Every measurable original L¹∩L∞ function is actually made into its original L²
class. Its literal spatial Riesz transform agrees with the common spectral inverse
and the real part has the exact a.e. kernel representative of the source.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.RieszOriginalInverseTests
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


/-- The genuine original L² vector associated with an arbitrary original bounded L¹ function. -/
def vector (f : X → ℝ) (hf : Integrable f μ) (hb : MemLp f ∞ μ) : Lp ℝ 2 μ :=
  (BoundedTests.memLp_two hf hb).toLp f

omit [SFinite μ] in
/-- The constructed original L² vector has exactly the original supplied function a.e. -/
theorem vector_ae (f : X → ℝ) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    vector μ f hf hb =ᵐ[μ] f := MemLp.coeFn_toLp _

/-- An actual Riesz test with the original raw function as its literal representative. -/
def test (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : X → ℝ) (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    RieszSobolev.TestSpace μ γ p hp :=
  ⟨f, RieszBoundedTests.mem_testSpace μ p hp hn hmass r C hu γ hγ
    (by linarith) hsym hCK hfm hf hb⟩

/-- Actual spatial Riesz transforms respect the a.e. original-vector representative conversion. -/
theorem transform_vector (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : X → ℝ) (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    RieszSobolev.transform μ γ p hp (test μ p hp hn hmass hsym r C hu hCK
      γ hγ hγr f hfm hf hb) =
        RieszSobolev.transform μ γ p hp (RieszOriginalInverse.test μ p hp hn hmass hsym r C hu hCK
          γ hγ hγr (vector μ f hf hb) (hf.congr (vector_ae μ f hf hb).symm)
            (hb.ae_eq (vector_ae μ f hf hb).symm)) := by
  apply Lp.ext
  filter_upwards [RieszSobolev.transform_ae_eq μ γ p hp
    (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hfm hf hb),
    RieszSobolev.transform_ae_eq μ γ p hp
      (RieszOriginalInverse.test μ p hp hn hmass hsym r C hu hCK γ hγ hγr
        (vector μ f hf hb) (hf.congr (vector_ae μ f hf hb).symm)
          (hb.ae_eq (vector_ae μ f hf hb).symm))] with x hraw hvec
  rw [hraw, hvec]
  change (∫ y, (RieszKernel.kernel γ p x y).toReal * f y ∂μ) =
    ∫ y, (RieszKernel.kernel γ p x y).toReal * vector μ f hf hb y ∂μ
  apply integral_congr_ae
  filter_upwards [vector_ae μ f hf hb] with y hy
  rw [hy]

/-- Every measurable original L¹∩L∞ function satisfies exact common spectral/spatial agreement. -/
theorem inverse_eq_transform (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : X → ℝ) (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    ∃ hd : ofReal μ (vector μ f hf hb) ∈
      SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
        ⟨ofReal μ (vector μ f hf hb), hd⟩ =
          ofReal μ (RieszSobolev.transform μ γ p hp
            (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hfm hf hb)) := by
  obtain ⟨hd, heq⟩ := RieszOriginalInverse.inverse_eq_transform μ p hp hn hmass hsym r C hu hc hCK
    γ hγ hγr (vector μ f hf hb) (hf.congr (vector_ae μ f hf hb).symm)
      (hb.ae_eq (vector_ae μ f hf hb).symm)
  refine ⟨hd, heq.trans ?_⟩
  exact congrArg (ofReal μ)
    (transform_vector μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hfm hf hb).symm

/-- Literal a.e. spatial kernel representation for the real part of the actual common inverse. -/
theorem kernel_rep (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : X → ℝ) (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    ∃ hd : ofReal μ (vector μ f hf hb) ∈
      SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      (realPart μ (SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
        ⟨ofReal μ (vector μ f hf hb), hd⟩) : X → ℝ) =ᵐ[μ]
          (fun x ↦ ∫ y, (RieszKernel.kernel γ p x y).toReal * f y ∂μ) := by
  obtain ⟨hd, heq⟩ := inverse_eq_transform
    μ p hp hn hmass hsym r C hu hc hCK γ hγ hγr f hfm hf hb
  refine ⟨hd, ?_⟩
  rw [heq, HeatResolventComplexification.realPart_ofReal]
  exact RieszSobolev.transform_ae_eq μ γ p hp
    (test μ p hp hn hmass hsym r C hu hCK γ hγ hγr f hfm hf hb)

end BCCK.RieszOriginalInverseTests
