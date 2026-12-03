module
public import BCCK.WhiteTwoIntervalMoments
public import BCCK.SampleKernelAverage
public import BCCK.MiddleKernelJensen

/-! # Exact samplewise three-interval composition of the original white operator -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteThreeIntervalComposition
open FundamentalWhiteJoint WhiteNonnegativeKernel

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
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => WhiteNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "Z" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C


local notation "Aug" => fun a t ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a t)) P


local notation "G" => WhiteIntervalJointVersion.kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "U" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (K a t ha ht) f
local notation "V" => fun a t ha ht f ↦ NonnegativeKernelOperator.apply μ (G a t ha ht) f
local notation "mX" => (inferInstance : MeasurableSpace X)


local notation "hKm" => WhiteNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC
  hr hr1 hl hu D basis
local notation "hGm" => WhiteIntervalJointVersion.measurable_kernel_ambient μ p heat β r dw c C hdw hc hC
  hr hr1 hl hu D basis
local notation "hGe" => WhiteIntervalJointVersion.kernel_ae μ p heat β r dw c C hdw hc hC
  hr hr1 hl hu D basis
local notation "hVe" => WhiteIntervalJointVersion.profile_ae μ p heat β r dw c C hdw hc hC
  hr hr1 hl hu D basis
local notation "hVm" => WhiteTwoIntervalMoments.measurable_profile_ambient μ p heat β r dw c C
  hdw hc hC hr hr1 hl hu D basis
local notation "M" => SampleKernelAverage.apply μ

include s hB hp hlaw hadapt hsmp hstart in
/-- Three successive original deterministic intervals give the literal nested kernel integral. -/
theorem interval (a b d t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hdt : d < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    (fun ω ↦ U a t ha ((hab.trans hbd).trans hdt) f (x,ω)) =ᵐ[P]
      (fun ω ↦ MiddleKernelJensen.nested μ (G b d (ha.trans hab.le) hbd)
        (fun q ↦ G d t (ha.trans (hab.trans hbd).le) hdt ((x,q.1),q.2))
        (V a b ha hab f) (ω,ω)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let Gb := G b d (ha.trans hab.le) hbd
  let Gd := G d t (ha.trans (hab.trans hbd).le) hdt
  let Fb := V a b ha hab f
  let Fc := M Gb Fb
  have hFbm : Measurable Fb := hVm a b ha hab f hf
  have hFcm : Measurable Fc := SampleKernelAverage.measurable_apply μ Gb
    (hGm b d (ha.trans hab.le) hbd) Fb hFbm
  have hec (y : X) : (fun ω ↦ Fc (y,ω)) =ᵐ[P]
      fun ω ↦ U a d ha (hab.trans hbd) f (y,ω) := by
    have hC := WhiteTwoIntervalMoments.compose_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC hr hr1 hl hu D basis a b d ha hab hbd f hf y
    have he := KernelAverageCongruence.average_ae μ P Gb (K b d (ha.trans hab.le) hbd)
      (hGm b d (ha.trans hab.le) hbd) (hKm b d (ha.trans hab.le) hbd) y
      (hGe b d (ha.trans hab.le) hbd y) Fb
    exact he.trans hC.symm
  have hUc : Measurable (U a d ha (hab.trans hbd) f) :=
    NonnegativeKernelOperator.measurable_apply μ _ (hKm a d ha (hab.trans hbd)) f hf
  have hKc := WhiteNonnegativeKernel.compose_profile μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC hr hr1 hl hu D basis a d t ha (hab.trans hbd) hdt f hf x
  have hEq := SampleKernelAverage.congr_ae μ Gd (hGm d t (ha.trans (hab.trans hbd).le) hdt)
    Fc hFcm P (K d t (ha.trans (hab.trans hbd).le) hdt)
    (hKm d t (ha.trans (hab.trans hbd).le) hdt) (U a d ha (hab.trans hbd) f) hUc
    (hGe d t (ha.trans (hab.trans hbd).le) hdt) hec x
  exact hKc.trans hEq.symm

end BCCK.WhiteThreeIntervalComposition
