module
public import BCCK.ColoredConditionalMoments

/-! # Exact two-interval moment comparisons for the actual colored solution operators -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredTwoIntervalMoments
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C


local notation "Aug" => fun a t ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a t)) P


local notation "G" => ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f
local notation "V" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (G a t ha ht) f
local notation "mX" => (inferInstance : MeasurableSpace X)

/-- The early joint profile uses just the original interval noises. -/
theorem measurable_profile (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    @Measurable _ _ ((mX).prod (Aug a t)) _ (V a t ha hat f) :=
  @NonnegativeKernelOperator.measurable_apply X Ω mX (Aug a t) μ _ (G a t ha hat)
    (ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis a t ha hat) f hf

local notation "hsub" => fun a t ↦ @PAM.IndependenceCompletion.augment_le Ω mΩ P _
  (D.supportedSigma (Ioo a t)) (D.supportedSigma_le (Ioo a t))

theorem measurable_profile_ambient (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (V a t ha hat f) :=
  (measurable_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat f hf).mono
    (MeasurableSpace.prod_mono le_rfl (hsub a t)) le_rfl

local notation "hV" => measurable_profile_ambient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "hVae" => ColoredExtendedIntervalKernel.profile_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

local notation "hU" => fun a t ha ht f hf ↦ NonnegativeKernelOperator.measurable_apply μ (K a t ha ht)
  (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha ht)
  f hf

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Original composition holds with the jointly interval-measurable earlier profile. -/
theorem compose_ae (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    (fun ω ↦ U a t ha (hab.trans hbt) f (x,ω)) =ᵐ[P]
      (fun ω ↦ ConditionalSpatialMoments.average μ (K b t (ha.trans hab.le) hbt) x
        (V a b ha hab f) (ω,ω)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hc := ColoredNonnegativeKernel.compose_profile μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b t ha hab hbt f hf x
  have he := KernelAverageCongruence.input_ae μ P (K b t (ha.trans hab.le) hbt) x
    (V a b ha hab f) (U a b ha hab f) (hV a b ha hab f hf) (hU a b ha hab f hf)
    (hVae a b ha hab f)
  exact hc.trans he.symm

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [P.IsComplete] in
private theorem independent (a b t : ℝ) :
    Indep (Aug a b) (Aug b t) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact OriginalIntervalIndependence.independent_augmented D measurableSet_Ioo measurableSet_Ioo
    (disjoint_left.mpr (fun _ hy hz ↦ lt_asymm hy.2 hz.1))

private theorem weighted_ae (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (f : X → ℝ≥0∞) (hf : Measurable f) (w : X → ℝ≥0∞) (x : X) :
    (fun ω ↦ ∫⁻ y, w y * V a b ha hab f (y,ω) ∂μ) =ᵐ[P]
      (fun ω ↦ ∫⁻ y, w y * U a b ha hab f (y,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let W : (X × X) × Ω → ℝ≥0∞ := fun q ↦ w q.1.2
  exact KernelAverageCongruence.input_ae μ P W x (V a b ha hab f) (U a b ha hab f)
    (hV a b ha hab f hf) (hU a b ha hab f hf) (hVae a b ha hab f)

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The actual two-interval colored flow satisfies the Jensen lower bound on its original heat average. -/
theorem lower (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (∫⁻ y, ENNReal.ofReal (p (t-b) x y) * U a b ha hab f (y,ω) ∂μ) ^ q ∂P) ≤
      ∫⁻ ω, U a t ha (hab.trans hbt) f (x,ω) ^ q ∂P := by
  have h := ColoredConditionalMoments.lower μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis b t (ha.trans hab.le) hbt x q hq
    ⟨Aug a b,hsub a b⟩ (independent μ p heat γ D a b t) (V a b ha hab f)
    (measurable_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab f hf)
  have hleft := weighted_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab
    f hf (fun y ↦ ENNReal.ofReal (p (t-b) x y)) x
  have hright := compose_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C
    hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b t ha hab hbt f hf x
  exact (lintegral_congr_ae (hleft.mono (fun _ he ↦ congrArg (· ^ q) he))).ge.trans
    (h.trans_eq (lintegral_congr_ae (hright.symm.mono (fun _ he ↦ congrArg (· ^ q) he))))

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Actual two-interval colored smoothing holds on every original nonnegative initial profile. -/
theorem upper (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧
      ∀ (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
        (f : X → ℝ≥0∞) (_ : Measurable f) (x : X),
        (∫⁻ ω, U a t ha (hab.trans hbt) f (x,ω) ^ q ∂P) ≤
          ∫⁻ ω, (ENNReal.ofReal (A*Real.exp (E*(t-b))) *
            (∫⁻ y, ENNReal.ofReal (p (σ*(t-b)) x y) * U a b ha hab f (y,ω) ∂μ)) ^ q ∂P := by
  obtain ⟨A,E,hA,hE,h⟩ := ColoredConditionalMoments.upper μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a b t ha hab hbt f hf x
  have h' := h b t (ha.trans hab.le) hbt x ⟨Aug a b,hsub a b⟩ (independent μ p heat γ D a b t)
    (V a b ha hab f)
    (measurable_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab f hf)
  have hright := weighted_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a b ha hab
    f hf (fun y ↦ ENNReal.ofReal (p (σ*(t-b)) x y)) x
  have hleft := compose_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C
    hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b t ha hab hbt f hf x
  exact (lintegral_congr_ae (hleft.mono (fun _ he ↦ congrArg (· ^ q) he))).le.trans
    (h'.trans_eq (lintegral_congr_ae (hright.mono (fun _ he ↦
      congrArg (fun z : ℝ≥0∞ ↦ (ENNReal.ofReal (A*Real.exp (E*(t-b))) * z) ^ q) he))))

end BCCK.ColoredTwoIntervalMoments
