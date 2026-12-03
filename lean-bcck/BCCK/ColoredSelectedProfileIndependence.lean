module
public import BCCK.FundamentalColoredProfileIndependence
public import BCCK.CoarserKernelProfile
public import BCCK.KernelProfilePositivePart

/-! # Actual original colored profile-code independence on arbitrary endpoint selections

Coarser interval information is derived from genuine original section classes. This allows
original fixed rows and columns on any SFinite spatial restriction, without evaluating an
L² class modulo product-spatial null sets at a single endpoint.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.ColoredSelectedProfileIndependence
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))



variable {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
  (ν : Measure A) [SFinite ν] (b : A → X × X) (hb : Measurable b)
local notation "Shift" => fun a ha ↦ IsonormalTimeTransport.data D (TemporalExtension.shift a ha)
local notation "M" => fun a T ↦ D.supportedSigma (Ioo a (a+T))
local notation "F" => fun d T hT ↦ FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b T hT
local notation "MF" => fun d T hT ↦
  FundamentalColoredProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b hb T hT
local notation "Q" => fun a ha T hT ↦ KernelProfileLaw.profile ν (F (Shift a ha) T hT)
  (MF (Shift a ha) T hT)

include hb in
/-- Every selected original spatial profile uses its actual completed interval information. -/
theorem measurable_profile (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν))
      (PAM.IndependenceCompletion.augment (M a T) P) (borel _) (Q a ha T hT) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let d := Shift a ha
  let q : A → Parameter X := fun z ↦ ⟨(T,b z),hT⟩
  have hq : Measurable q := (measurable_const.prodMk hb).subtype_mk
  let U := fun z : Parameter X ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu
    d basis z.val.1 z.property z.val.2.1 z.val.2.2
  have hu' : StronglyMeasurable U := FundamentalColoredJoint.stronglyMeasurable_value μ p heat β
    r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis
  have hrep (z : A) : (fun ω ↦ F d T hT (z,ω)) =ᵐ[P] U (q z) :=
    FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis (q z)
  refine CoarserKernelProfile.measurable_profile_of_augment_sections P (M a T)
    (D.supportedSigma_le _) ν (F d T hT) (MF d T hT) (U ∘ q) (hu'.comp_measurable hq) ?_ hrep
  intro z
  have h := FundamentalColoredProfileIndependence.interval_measurable μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a ha (q z)
  exact h.stronglyMeasurable.aestronglyMeasurable.congr (hrep z)

include hb in
/-- The actual selected positive profile code retains the same original interval sigma algebra. -/
theorem measurable_positive_profile (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν))
      (PAM.IndependenceCompletion.augment (M a T) P) (borel _)
      (KernelProfileLaw.profile ν (fun q ↦ max 0 (F (Shift a ha) T hT q))
        (measurable_const.max (MF (Shift a ha) T hT))) := by
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  borelize (↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)))
  have hp : Measurable (Lp.posPart : Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν) → _) :=
    Lp.continuous_posPart.measurable
  have hm := hp.comp (measurable_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis ν b hb a ha T hT)
  simpa only [Function.comp_def,← KernelProfilePositivePart.profile] using hm

variable (b₂ : A → X × X) (hb₂ : Measurable b₂)
local notation "F₂" => fun d T hT ↦ FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b₂ T hT
local notation "MF₂" => fun d T hT ↦
  FundamentalColoredProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b₂ hb₂ T hT

include hb hb₂ in
/-- Actual selected Borel profile codes on disjoint intervals are independent on SAME Ω/P. -/
theorem independent (a t a₂ s : ℝ) (ha : 0 ≤ a) (ht : 0 < t) (hb₀ : 0 ≤ a₂) (hs : 0 < s)
    (hdis : Disjoint (Ioo a (a+t)) (Ioo a₂ (a₂+s))) :
    @IndepFun Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν))
      (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ (borel _) (borel _)
      (KernelProfileLaw.profile ν (fun q ↦ max 0 (F (Shift a ha) t ht q))
        (measurable_const.max (MF (Shift a ha) t ht)))
      (KernelProfileLaw.profile ν (fun q ↦ max 0 (F₂ (Shift a₂ hb₀) s hs q))
        (measurable_const.max (MF₂ (Shift a₂ hb₀) s hs))) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hi := OriginalIntervalIndependence.independent_augmented D
    measurableSet_Ioo measurableSet_Ioo hdis
  exact indep_of_indep_of_le hi
    (measurable_positive_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis ν b hb a ha t ht).comap_le
    (measurable_positive_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis ν b₂ hb₂ a₂ hb₀ s hs).comap_le
end BCCK.ColoredSelectedProfileIndependence
