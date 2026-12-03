module

public import BCCK.RieszOriginalSpectralPairing
public import BCCK.SourceHeatGeneratorIdentification

/-! # Original source semigroup and generator in the actual Riesz spectral calculus

The source semigroup supplies the original C0 contract through literal kernel
identification. The same actual resolvent is related to the entire given generator
graph and defines the common inverse cutoff operator. No independent orbit-continuity
or spectral/spatial agreement premise is imposed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.SourceRieszSpectralAgreement
open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s

/-- The original source resolvent, constructed by the actual vectorwise Laplace integral. -/
def resolvent : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := HeatLaplaceResolvent.operator μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu hc

/-- The actual common complex-linear inverse cutoff operator for the original source heat. -/
def inverse (γ : ℝ) (hγ : 0 < γ) : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ :=
  SpectralCutoffDomain.partialInverse μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ

/-- The complete original unbounded generator graph is tied to this very same actual resolvent. -/
theorem generator_graph_iff (f a : Lp ℝ 2 μ) :
    (f, a) ∈ s.generator.graph ↔ resolvent μ p k r C hu s (f - a) = f :=
  SourceHeatGeneratorIdentification.source_graph_iff_resolvent μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu s k.chapman f a

/-- The original source time operators agree literally with the constructed heat at every real time. -/
theorem evolution_eq (t : ℝ) :
    HeatL2Decay.evolution μ p k.measurable k.nonneg k.mass k.symmetric r C hu t =
      s.operator t.toNNReal :=
  SourceHeatGeneratorIdentification.evolution_eq_extend μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu s t

/-- The Gamma formula uses the actual given source operators; its C0 premise is derived. -/
theorem bochner_gamma (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (f : Lp ℝ 2 μ)
    (hf : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * ‖s.operator t.toNNReal f‖) (Ioi 0)) :
    ∃ hd : ofReal μ f ∈ (inverse μ p k r C hu s γ hγ).domain,
      inverse μ p k r C hu s γ hγ ⟨ofReal μ f, hd⟩ =
        ofReal μ ((Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ),
          t ^ (γ - 1) • s.operator t.toNNReal f) := by
  have hactual : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖HeatL2Decay.evolution μ p k.measurable k.nonneg k.mass k.symmetric r C hu t f‖)
        (Ioi 0) := by
    simpa only [evolution_eq μ p k r C hu s] using hf
  obtain ⟨hd, heq⟩ := OriginalInverseReal.bochner_gamma μ p
    k.measurable k.nonneg k.mass k.symmetric r C hu hc k.chapman hr γ hγ f hactual
  refine ⟨hd, ?_⟩
  change SpectralCutoffDomain.inverse μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ ⟨ofReal μ f, hd⟩ = _
  simpa only [OriginalInverseReal.weightedHeat, evolution_eq μ p k r C hu s] using heq

/-- Every original bounded integrable test has the literal Riesz kernel representation in this source inverse. -/
theorem kernel_rep (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f : X → ℝ) (hfm : Measurable f) (hf : Integrable f μ) (hb : MemLp f ∞ μ) :
    ∃ hd : ofReal μ (RieszOriginalInverseTests.vector μ f hf hb) ∈
        (inverse μ p k r C hu s γ hγ).domain,
      (realPart μ (inverse μ p k r C hu s γ hγ
        ⟨ofReal μ (RieszOriginalInverseTests.vector μ f hf hb), hd⟩) : X → ℝ) =ᵐ[μ]
          (fun x ↦ ∫ y, (RieszKernel.kernel γ p x y).toReal * f y ∂μ) :=
  RieszOriginalInverseTests.kernel_rep μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ hγr f hfm hf hb

/-- The exact original source inverse has the absolutely convergent Sobolev covariance pairing. -/
theorem inner_inverse (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r / 2)
    (f g : X → ℝ) (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f μ) (hg : Integrable g μ) (hfb : MemLp f ∞ μ) (hgb : MemLp g ∞ μ) :
    ∃ hdf : ofReal μ (RieszOriginalInverseTests.vector μ f hf hfb) ∈
        (inverse μ p k r C hu s γ hγ).domain,
      ∃ hdg : ofReal μ (RieszOriginalInverseTests.vector μ g hg hgb) ∈
          (inverse μ p k r C hu s γ hγ).domain,
        Integrable (fun q : X × X ↦ f q.1 * g q.2 *
          (RieszKernel.kernel (2 * γ) p q.1 q.2).toReal) (μ.prod μ) ∧
        inner ℝ
          (realPart μ (inverse μ p k r C hu s γ hγ
            ⟨ofReal μ (RieszOriginalInverseTests.vector μ f hf hfb), hdf⟩))
          (realPart μ (inverse μ p k r C hu s γ hγ
            ⟨ofReal μ (RieszOriginalInverseTests.vector μ g hg hgb), hdg⟩)) =
              ∫ y, ∫ z, f y * g z * (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ :=
  RieszOriginalSpectralPairing.inner_inverse μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ hγr f g hfm hgm hf hg hfb hgb

end BCCK.SourceRieszSpectralAgreement
