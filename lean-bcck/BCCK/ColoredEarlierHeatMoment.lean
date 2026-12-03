module
public import BCCK.IndependentSigmaMiddleKernel
public import BCCK.ColoredTwoIntervalMoments

/-! # Jensen replacement of the actual earlier colored interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredEarlierHeatMoment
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




local notation "hsub" => fun a t ↦ @PAM.IndependenceCompletion.augment_le Ω mΩ P _
  (D.supportedSigma (Ioo a t)) (D.supportedSigma_le (Ioo a t))

/-- Literal deterministic heat averaging on the original nonnegative measured space. -/
def heatProfile (T : ℝ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (p T x y)*f y ∂μ
local notation "HP" => heatProfile μ p

include heat in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual deterministic heat profile is Borel. -/
theorem measurable_heatProfile (T : ℝ) (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (HP T f) := by
  have hm : Measurable (fun z : X × X ↦ ENNReal.ofReal (p T z.1 z.2) * f z.2) :=
    (heat.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul
      (hf.comp measurable_snd)
  exact hm.lintegral_prod_right'

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The original two-interval moment is bounded below after replacing the earlier interval by its heat mean. -/
theorem lower (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, U b t (ha.trans hab.le) hbt (HP (b-a) f) (x,ω)^q ∂P) ≤
      ∫⁻ ω, U a t ha (hab.trans hbt) f (x,ω)^q ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let K₀ := G a b ha hab
  let K₁ := G b t (ha.trans hab.le) hbt
  let v : X × Ω → ℝ≥0∞ := fun y ↦ f y.1
  let g : X × Ω → ℝ≥0∞ := fun y ↦ K₁ ((x,y.1),y.2)
  let H : X → X → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (p (b-a) x y)
  have hH : Measurable (Function.uncurry H) :=
    (heat.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hK₀ : @Measurable _ _ (((mX).prod mX).prod (Aug a b)) _ K₀ :=
    ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis a b ha hab
  have hg : @Measurable _ _ ((mX).prod (Aug b t)) _ g := by
    have he : @Measurable (X × Ω) ((X × X) × Ω) ((mX).prod (Aug b t))
        (((mX).prod mX).prod (Aug b t)) (fun y ↦ ((x,y.1),y.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact (ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis b t (ha.trans hab.le) hbt).comp he
  have hv : @Measurable _ _ ((mX).prod (Aug b t)) _ v := hf.comp measurable_fst
  have hi := OriginalIntervalIndependence.independent_augmented D
    (A := Ioo b t) (B := Ioo a b) measurableSet_Ioo measurableSet_Ioo
    (disjoint_left.mpr (fun y hy hy' ↦ lt_asymm hy.1 hy'.2))
  have hmean (x y : X) : (∫⁻ ω, K₀ ((x,y),ω) ∂P) = H x y :=
    (lintegral_congr_ae (ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis a b ha hab x y)).trans
      (ColoredNonnegativeKernel.mean_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
        β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b ha hab x y)
  have hL := IndependentSigmaMiddleKernel.replace_mean μ P (hsub b t) (hsub a b) hi K₀ hK₀
    g v hg hv H hH hmean q hq
  have he := ColoredExtendedIntervalKernel.profile_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis b t (ha.trans hab.le) hbt (HP (b-a) f) x
  have hleft : (∫⁻ ω, V b t (ha.trans hab.le) hbt (HP (b-a) f) (x,ω)^q ∂P) =
      ∫⁻ ω, U b t (ha.trans hab.le) hbt (HP (b-a) f) (x,ω)^q ∂P :=
    lintegral_congr_ae (he.mono (fun _ h ↦ congrArg (· ^ q) h))
  have hComp := ColoredTwoIntervalMoments.compose_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b t ha hab hbt f hf x
  have hsame := KernelAverageCongruence.average_ae μ P K₁ (K b t (ha.trans hab.le) hbt)
    (ColoredExtendedIntervalKernel.measurable_kernel_ambient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis b t (ha.trans hab.le) hbt)
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis b t (ha.trans hab.le) hbt)
    x (ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis b t (ha.trans hab.le) hbt x) (V a b ha hab f)
  have hright : (∫⁻ ω, MiddleKernelJensen.nested μ K₀ g v (ω,ω)^q ∂P) =
      ∫⁻ ω, U a t ha (hab.trans hbt) f (x,ω)^q ∂P :=
    lintegral_congr_ae ((hsame.trans hComp.symm).mono (fun _ h ↦ congrArg (· ^ q) h))
  exact hleft.ge.trans (hL.trans_eq hright)

end BCCK.ColoredEarlierHeatMoment
