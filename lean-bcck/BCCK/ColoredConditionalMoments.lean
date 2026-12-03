module
public import BCCK.IndependentSigmaSpatialMoments
public import BCCK.KernelAverageCongruence
public import BCCK.ColoredExtendedIntervalKernel
public import BCCK.ColoredKernelMoment

/-! # Original colored conditional profile smoothing and Jensen -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredConditionalMoments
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

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem interval_le (a t : ℝ) : Aug a t ≤ mΩ :=
  @PAM.IndependenceCompletion.augment_le Ω mΩ P _ (D.supportedSigma (Ioo a t))
    (D.supportedSigma_le (Ioo a t))

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- An independent earlier data profile satisfies Jensen with the exact colored heat mean. -/
theorem lower (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x : X) (q : ℝ) (hq : 1 ≤ q)
    (m : {n : MeasurableSpace Ω // n ≤ mΩ}) (hi : Indep m.val (Aug a t) P)
    (f : X × Ω → ℝ≥0∞) (hf : @Measurable _ _ ((‹MeasurableSpace X›).prod m.val) _ f) :
    (∫⁻ ω, (∫⁻ y, ENNReal.ofReal (p (t-a) x y) * f (y,ω) ∂μ) ^ q ∂P) ≤
      ∫⁻ ω, ConditionalSpatialMoments.average μ (K a t ha hat) x f (ω,ω) ^ q ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hA := interval_le μ p heat γ D a t
  let G := ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  have hG := ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  have hE := ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  have hGa : Measurable G := hG.mono (MeasurableSpace.prod_mono le_rfl hA) le_rfl
  have hKa := ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  let H : X → X → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (p (t-a) x y)
  have hH : Measurable (H x) :=
    (heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hM (y : X) : (∫⁻ ω, G ((x,y),ω) ∂P) = H x y :=
    (lintegral_congr_ae (hE x y)).trans
      (ColoredNonnegativeKernel.mean_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
        β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a t ha hat x y)
  have hL := IndependentSigmaSpatialMoments.lower μ P m.property hA hi G hG x f hf H hH hM q hq
  have hEq := KernelAverageCongruence.average_ae μ P G (K a t ha hat) hGa hKa x (hE x) f
  exact hL.trans_eq (lintegral_congr_ae (hEq.mono (fun ω h ↦ congrArg (· ^ q) h)))

/-- Exact colored conditional smoothing over every independent original data profile. -/
theorem upper (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧
      ∀ (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x : X)
        (m : {n : MeasurableSpace Ω // n ≤ mΩ}) (_ : Indep m.val (Aug a t) P)
        (f : X × Ω → ℝ≥0∞) (_ : @Measurable _ _ ((‹MeasurableSpace X›).prod m.val) _ f),
        (∫⁻ ω, ConditionalSpatialMoments.average μ (K a t ha hat) x f (ω,ω) ^ q ∂P) ≤
          ∫⁻ ω, (ENNReal.ofReal (A*Real.exp (E*(t-a))) *
            (∫⁻ y, ENNReal.ofReal (p (σ*(t-a)) x y) * f (y,ω) ∂μ)) ^ q ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨A,E,hA,hE,hB⟩ := ColoredKernelMoment.kernel_moment μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a t ha hat x m hi f hf
  have hAug := interval_le μ p heat γ D a t
  let G := ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  have hG := ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  have hGae := ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  have hGa : Measurable G := hG.mono (MeasurableSpace.prod_mono le_rfl hAug) le_rfl
  have hKa := ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat
  let k := A*Real.exp (E*(t-a))
  let τ := σ*(t-a)
  have hk : 0 < k := mul_pos hA (Real.exp_pos _)
  have hτ : 0 < τ := mul_pos (HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (by positivity) hC)
    (sub_pos.mpr hat)
  have hM : Measurable (fun y ↦ p τ x y) :=
    heat.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  let H : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (k*p τ x y)
  have hH : Measurable H := (measurable_const.mul hM).ennreal_ofReal
  have hp0 (y : X) : 0 < p τ x y :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hτ _)) (Real.exp_pos _)).trans_le (hl τ hτ x y)
  have hH0 (y : X) : H y ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hk (hp0 y))
  have hGM (y : X) : (∫⁻ ω, G ((x,y),ω) ^ q ∂P) ≤ H y ^ q :=
    (lintegral_congr_ae ((hGae x y).mono (fun _ h ↦ congrArg (· ^ q) h))).le.trans (hB a t ha hat x y)
  have hU := IndependentSigmaSpatialMoments.upper μ P m.property hAug hi G hG x f hf H hH hH0
    (fun _ ↦ ENNReal.ofReal_ne_top) q hq hGM
  have hEq := KernelAverageCongruence.average_ae μ P G (K a t ha hat) hGa hKa x (hGae x) f
  refine (lintegral_congr_ae (hEq.mono (fun _ h ↦ congrArg (· ^ q) h))).ge.trans (hU.trans_eq ?_)
  apply lintegral_congr
  intro ω
  apply congrArg (· ^ q)
  have hfω : Measurable (fun y : X ↦ f (y,ω)) := hf.comp (measurable_id.prodMk measurable_const)
  simp only [H,ENNReal.ofReal_mul hk.le,mul_assoc]
  exact lintegral_const_mul _ (hM.ennreal_ofReal.mul hfω)
end BCCK.ColoredConditionalMoments
