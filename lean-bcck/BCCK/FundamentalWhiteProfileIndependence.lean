module
public import BCCK.FundamentalWhiteProfileLaw
public import BCCK.CoarserKernelProfile

/-! # Independence of actual original white profiles on disjoint deterministic intervals -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FundamentalWhiteProfileIndependence
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))



local notation "Shift" => fun a ha ↦ IsonormalTimeTransport.data D (TemporalExtension.shift a ha)
local notation "F" => fun d T hT ↦ FundamentalWhiteProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC hr hr1 hl hu d basis (id : X × X → X × X) T hT
local notation "MF" => fun d T hT ↦ FundamentalWhiteProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC hr hr1 hl hu d basis (id : X × X → X × X) measurable_id T hT
local notation "ρ" => μ.prod μ
local notation "M" => fun a T ↦ D.supportedSigma (Ioo a (a+T))
local notation "Q" => fun a ha T hT ↦ KernelProfileLaw.profile ρ (F (Shift a ha) T hT) (MF (Shift a ha) T hT)

/-- The actual white kernel as a spatial a.e. class uses only its completed original interval. -/
theorem measurable_profile (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ))
      (PAM.IndependenceCompletion.augment (M a T) P) (borel _) (Q a ha T hT) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let d := Shift a ha
  let q : X × X → Parameter X := fun b ↦ ⟨(T,b),hT⟩
  have hq : Measurable q := (measurable_const.prodMk measurable_id).subtype_mk
  let U := fun b : Parameter X ↦ FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu
    d basis b.val.1 b.property b.val.2.1 b.val.2.2
  have hu' : StronglyMeasurable U := FundamentalWhiteJoint.stronglyMeasurable_value p β μ heat
    r dw c C hdw hc hC hr hr1 hl hu d basis
  have hrep (b : X × X) : (fun ω ↦ F d T hT (b,ω)) =ᵐ[P] U (q b) :=
    FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu d basis (q b)
  refine CoarserKernelProfile.measurable_profile_of_augment_sections P (M a T)
    (D.supportedSigma_le _) ρ (F d T hT) (MF d T hT) (U ∘ q) (hu'.comp_measurable hq) ?_ hrep
  intro b
  have h := FundamentalWhiteInterval.interval_measurable μ p heat β r dw c C hdw hc hC
    hr hr1 hl hu D basis a ha (q b)
  exact h.stronglyMeasurable.aestronglyMeasurable.congr (hrep b)

/-- Every disjoint deterministic family of interval kernels is independent modulo μ⊗μ-null sets. -/
theorem independent {I : Type*} (a T : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hT : ∀ i, 0 < T i)
    (hdis : Pairwise (fun i j ↦ Disjoint (Ioo (a i) (a i+T i)) (Ioo (a j) (a j+T j)))) :
    @iIndepFun Ω I _ (fun _ ↦ ↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ)))
      (fun _ ↦ borel _) (fun i ↦ Q (a i) (ha i) (T i) (hT i)) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply iIndep_of_iIndep_of_le (OriginalIntervalIndependence.iIndep_augmented D
    (fun i ↦ Ioo (a i) (a i+T i)) (fun _ ↦ measurableSet_Ioo) hdis)
  intro i
  exact (measurable_profile μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    (a i) (ha i) (T i) (hT i)).comap_le

end BCCK.FundamentalWhiteProfileIndependence
