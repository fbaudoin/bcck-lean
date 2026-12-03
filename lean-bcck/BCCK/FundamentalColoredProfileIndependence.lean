module
public import BCCK.FundamentalColoredProfileLaw
public import BCCK.FundamentalColoredPast
public import BCCK.CoarserKernelProfile

/-! # Independence of actual original colored profiles on disjoint deterministic intervals -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FundamentalColoredProfileIndependence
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


local notation "Shift" => fun a ha ↦ IsonormalTimeTransport.data D (TemporalExtension.shift a ha)
local notation "F" => fun d T hT ↦ FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis (id : X × X → X × X) T hT
local notation "MF" => fun d T hT ↦ FundamentalColoredProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis (id : X × X → X × X) measurable_id T hT
local notation "ρ" => μ.prod μ
local notation "M" => fun a T ↦ D.supportedSigma (Ioo a (a+T))
local notation "Q" => fun a ha T hT ↦ KernelProfileLaw.profile ρ (F (Shift a ha) T hT) (MF (Shift a ha) T hT)

/-- The actual colored kernel as a spatial a.e. class uses only its completed original interval. -/
theorem measurable_profile (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ))
      (PAM.IndependenceCompletion.augment (M a T) P) (borel _) (Q a ha T hT) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let d := Shift a ha
  let q : X × X → Parameter X := fun b ↦ ⟨(T,b),hT⟩
  have hq : Measurable q := (measurable_const.prodMk measurable_id).subtype_mk
  let U := fun b : Parameter X ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu
    d basis b.val.1 b.property b.val.2.1 b.val.2.2
  have hu' : StronglyMeasurable U := FundamentalColoredJoint.stronglyMeasurable_value μ p heat β
    r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis
  have hrep (b : X × X) : (fun ω ↦ F d T hT (b,ω)) =ᵐ[P] U (q b) :=
    FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis (q b)
  refine CoarserKernelProfile.measurable_profile_of_augment_sections P (M a T)
    (D.supportedSigma_le _) ρ (F d T hT) (MF d T hT) (U ∘ q) (hu'.comp_measurable hq) ?_ hrep
  intro b
  have h := FundamentalColoredPast.field_measurable μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu d basis (q b)
  have hl := ShiftedIntervalSigma.augmented_le D a ha T
  exact (h.mono hl le_rfl).stronglyMeasurable.aestronglyMeasurable.congr (hrep b)

/-- Every disjoint deterministic family of interval kernels is independent modulo μ⊗μ-null sets. -/
theorem independent {I : Type*} (a T : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hT : ∀ i, 0 < T i)
    (hdis : Pairwise (fun i j ↦ Disjoint (Ioo (a i) (a i+T i)) (Ioo (a j) (a j+T j)))) :
    @iIndepFun Ω I _ (fun _ ↦ ↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ)))
      (fun _ ↦ borel _) (fun i ↦ Q (a i) (ha i) (T i) (hT i)) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply iIndep_of_iIndep_of_le (OriginalIntervalIndependence.iIndep_augmented D
    (fun i ↦ Ioo (a i) (a i+T i)) (fun _ ↦ measurableSet_Ioo) hdis)
  intro i
  exact (measurable_profile μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    (a i) (ha i) (T i) (hT i)).comap_le

/-- Every actual scalar section of a shifted colored interval uses only its own completed noise. -/
theorem interval_measurable (a : ℝ) (ha : 0 ≤ a) (b : Parameter X) :
    Measurable[PAM.IndependenceCompletion.augment
      (D.supportedSigma (Ioo a (a+b.val.1))) P]
      (fun ω ↦ FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD
        hl hu D basis a ha (b,ω)) := by
  have h := FundamentalColoredPast.field_measurable μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu (Shift a ha) basis b
  exact h.mono (ShiftedIntervalSigma.augmented_le D a ha b.val.1) le_rfl

/-- Full coordinate families of actual disjoint colored interval kernels are independent. -/
theorem independent_coordinates {I : Type*} (a T : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hT : ∀ i, 0 < T i)
    (hdis : Pairwise (fun i j ↦ Disjoint (Ioo (a i) (a i+T i)) (Ioo (a j) (a j+T j)))) :
    iIndepFun (fun i ω (b : X × X) ↦ FundamentalColoredInterval.field μ p heat β r dw c C
      hdw hc hC γ hγ h2γr hD hl hu D basis (a i) (ha i) (⟨(T i,b),hT i⟩,ω)) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply iIndep_of_iIndep_of_le (OriginalIntervalIndependence.iIndep_augmented D
    (fun i ↦ Ioo (a i) (a i+T i)) (fun _ ↦ measurableSet_Ioo) hdis)
  intro i
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro b
  exact (interval_measurable μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    (a i) (ha i) ⟨(T i,b),hT i⟩).comap_le

end BCCK.FundamentalColoredProfileIndependence
