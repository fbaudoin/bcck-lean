module
public import BCCK.ColoredThreeIntervalComposition
public import BCCK.IndependentSigmaMiddleKernel
public import Mathlib.Probability.Independence.Integration

/-! # The actual colored three-interval rank-one moment comparison -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredThreeIntervalLower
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



local notation "ΣA" => fun L ↦ PAM.IndependenceCompletion.augment (D.supportedSigma L) P
local notation "hΣ" => fun L ↦ @PAM.IndependenceCompletion.augment_le Ω mΩ P _
  (D.supportedSigma L) (D.supportedSigma_le L)

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Replacing the genuine independent middle interval gives the source rank-one product lower bound. -/
theorem comparison (a b d t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbd : b < d) (hdt : d < t)
    (f v : X → ℝ≥0∞) (hf : Measurable f) (hv : Measurable v) (x : X)
    (k : ℝ≥0∞) (hk : ∀ z y, k*v z*v y ≤ ENNReal.ofReal (p (d-b) z y))
    (q : ℝ) (hq : 1 ≤ q) :
    k^q*(∫⁻ ω, U d t (ha.trans (hab.trans hbd).le) hdt v (x,ω) ^ q ∂P)*
      (∫⁻ ω, (∫⁻ y, v y * U a b ha hab f (y,ω) ∂μ) ^ q ∂P) ≤
        ∫⁻ ω, U a t ha ((hab.trans hbd).trans hdt) f (x,ω) ^ q ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let A := Ioo a b
  let L := Ioo d t
  let M := Ioo b d
  have hA : MeasurableSet A := measurableSet_Ioo
  have hL : MeasurableSet L := measurableSet_Ioo
  have hM : MeasurableSet M := measurableSet_Ioo
  have hDis : Disjoint (A∪L) M := by
    apply disjoint_left.mpr
    rintro u (hu|hu) hm
    · exact lt_asymm hu.2 hm.1
    · exact lt_asymm hu.1 hm.2
  have hi := OriginalIntervalIndependence.independent_augmented D (hA.union hL) hM hDis
  have hLa : ΣA L ≤ ΣA (A∪L) :=
    PAM.IndependenceCompletion.augment_mono (D.supportedSigma_mono hL (hA.union hL) Set.subset_union_right)
  have hAa : ΣA A ≤ ΣA (A∪L) :=
    PAM.IndependenceCompletion.augment_mono (D.supportedSigma_mono hA (hA.union hL) Set.subset_union_left)
  let Kmid := G b d (ha.trans hab.le) hbd
  have hmid : @Measurable _ _ (((mX).prod mX).prod (ΣA M)) _ Kmid :=
    ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis b d (ha.trans hab.le) hbd
  let f₁ := V a b ha hab f
  let g₁ : X × Ω → ℝ≥0∞ := fun w ↦ G d t (ha.trans (hab.trans hbd).le) hdt ((x,w.1),w.2)
  have hf₁ : @Measurable _ _ ((mX).prod (ΣA A)) _ f₁ :=
    ColoredTwoIntervalMoments.measurable_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis a b ha hab f hf
  have hg₁ : @Measurable _ _ ((mX).prod (ΣA L)) _ g₁ := by
    have hb : @Measurable (X × Ω) ((X × X) × Ω) ((mX).prod (ΣA L))
        (((mX).prod mX).prod (ΣA L)) (fun w ↦ ((x,w.1),w.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact (ColoredExtendedIntervalKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD
      hl hu D basis d t (ha.trans (hab.trans hbd).le) hdt).comp hb
  have hf₁' := hf₁.mono (MeasurableSpace.prod_mono le_rfl hAa) le_rfl
  have hg₁' := hg₁.mono (MeasurableSpace.prod_mono le_rfl hLa) le_rfl
  let m : X → X → ℝ≥0∞ := fun z y ↦ ENNReal.ofReal (p (d-b) z y)
  have hMean (z y : X) : (∫⁻ ω, Kmid ((z,y),ω) ∂P) = m z y :=
    (lintegral_congr_ae
      (ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis b d (ha.trans hab.le) hbd z y)).trans
      (ColoredNonnegativeKernel.mean_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
        β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis b d (ha.trans hab.le) hbd z y)
  have hlow := IndependentSigmaMiddleKernel.lower μ P (hΣ (A∪L)) (hΣ M) hi Kmid hmid
    g₁ f₁ hg₁' hf₁' m hMean k v hv hk q hq
  have hcomp := ColoredThreeIntervalComposition.interval μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b d t ha hab hbd hdt f hf x
  have hright := lintegral_congr_ae (hcomp.symm.mono (fun _ h ↦ congrArg (· ^ q) h))
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ y, v y*f₁ (y,ω) ∂μ
  let J : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ z, g₁ (z,ω)*v z ∂μ
  have hF : @Measurable _ _ (ΣA A) _ F := by
    have he : @Measurable (Ω × X) ℝ≥0∞ ((ΣA A).prod mX) _
        (fun z ↦ v z.2*f₁ (z.2,z.1)) :=
      (hv.comp measurable_snd).mul (hf₁.comp measurable_swap)
    let : MeasurableSpace Ω := ΣA A
    exact he.lintegral_prod_right'
  have hJ : @Measurable _ _ (ΣA L) _ J := by
    have he : @Measurable (Ω × X) ℝ≥0∞ ((ΣA L).prod mX) _
        (fun z ↦ g₁ (z.2,z.1)*v z.2) :=
      (hg₁.comp measurable_swap).mul (hv.comp measurable_snd)
    let : MeasurableSpace Ω := ΣA L
    exact he.lintegral_prod_right'
  have hi' := OriginalIntervalIndependence.independent_augmented D hL hA (by
    apply disjoint_left.mpr
    intro u hu ha'
    have h1 : u < b := ha'.2
    have h2 : d < u := hu.1
    linarith)
  have hq0 := zero_le_one.trans hq
  have hμ := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (hΣ L) (hΣ A) hi' ((hJ.pow_const q).const_mul (k^q)) (hF.pow_const q)
  have hJac (ω : Ω) :
      (k*J ω*F ω)^q = k^q*J ω^q*F ω^q := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0,ENNReal.mul_rpow_of_nonneg _ _ hq0]
  have hJF : (∫⁻ ω, (k*J ω*F ω)^q ∂P) =
      k^q*(∫⁻ ω, J ω ^ q ∂P)*(∫⁻ ω, F ω ^ q ∂P) := by
    simp_rw [hJac]
    rw [hμ]
    rw [lintegral_const_mul _ ((hJ.pow_const q).mono (hΣ L) le_rfl)]
  have hJe := ColoredExtendedIntervalKernel.profile_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis d t (ha.trans (hab.trans hbd).le) hdt v x
  let W : (X × X) × Ω → ℝ≥0∞ := fun z ↦ v z.1.2
  have hK := ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis a b ha hab
  have hU := NonnegativeKernelOperator.measurable_apply μ _ hK f hf
  have hFe := KernelAverageCongruence.input_ae μ P W x f₁ (U a b ha hab f)
    (hf₁.mono (MeasurableSpace.prod_mono le_rfl (hΣ A)) le_rfl) hU
    (ColoredExtendedIntervalKernel.profile_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis a b ha hab f)
  have heJ : (∫⁻ ω, J ω ^ q ∂P) =
      ∫⁻ ω, U d t (ha.trans (hab.trans hbd).le) hdt v (x,ω) ^ q ∂P :=
    lintegral_congr_ae (hJe.mono (fun ω h ↦ congrArg (· ^ q) h))
  have heF : (∫⁻ ω, F ω ^ q ∂P) =
      ∫⁻ ω, (∫⁻ y, v y * U a b ha hab f (y,ω) ∂μ) ^ q ∂P :=
    lintegral_congr_ae (hFe.mono (fun ω h ↦ congrArg (· ^ q) h))
  change (∫⁻ ω, (k*J ω*F ω)^q ∂P) ≤ _ at hlow
  rwa [hJF,heJ,heF,hright] at hlow

end BCCK.ColoredThreeIntervalLower
