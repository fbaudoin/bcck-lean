module
public import BCCK.WhitePositiveKernelLaws
public import BCCK.KernelAverageCongruence

/-! # Joint versions of the actual white kernel in the original completed interval sigma algebra -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteIntervalJointVersion
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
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

local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)
local notation "D'" => IsonormalTimeTransport.data D
local notation "K" => WhiteNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "Aug" => fun a b ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a b)) P


local notation "Z" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis

/-- A joint kernel realization in the original completed interval sigma algebra,
with equality almost surely at each fixed original endpoint pair. -/
theorem exists_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    ∃ G : (X × X) × Ω → ℝ≥0∞,
      @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (Aug a t)) _ G ∧
      ∀ x y, (fun ω ↦ G ((x,y),ω)) =ᵐ[P] fun ω ↦ K a t ha hat ((x,y),ω) := by
  have hm : Aug a t ≤ mΩ := @PAM.IndependenceCompletion.augment_le Ω mΩ P _
    (D.supportedSigma (Ioo a t)) (D.supportedSigma_le (Ioo a t))
  let T := t-a
  have hT : 0 < T := sub_pos.mpr hat
  let d := D' (J a ha)
  let b : X × X → Parameter X := fun q ↦ ⟨(T,q),hT⟩
  have hb : Measurable b := (measurable_const.prodMk measurable_id).subtype_mk
  let v := fun q : Parameter X ↦ FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu
    d basis q.val.1 q.property q.val.2.1 q.val.2.2
  have hv : StronglyMeasurable (v ∘ b) :=
    (FundamentalWhiteJoint.stronglyMeasurable_value p β μ heat r dw c C hdw hc hC hr hr1 hl hu
      d basis).comp_measurable hb
  have hZ (q : X × X) : (fun ω ↦ Z a ha (b q,ω)) =ᵐ[P] (v ∘ b) q :=
    FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu d basis (b q)
  have hAm (q : X × X) : AEStronglyMeasurable[Aug a t] ((v ∘ b) q : Ω → ℝ) P := by
    have h := FundamentalWhiteInterval.interval_measurable μ p heat β r dw c C hdw hc hC hr hr1
      hl hu D basis a ha (b q)
    have he : a+(b q).val.1 = t := by dsimp only [b,T]; ring
    rw [he] at h
    exact h.stronglyMeasurable.aestronglyMeasurable.congr (hZ q)
  obtain ⟨g,hg,hgp⟩ := CoarserKernelProfile.exists_joint_version P (Aug a t) hm (v ∘ b) hv hAm
  let G : (X × X) × Ω → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (max 0 (g q))
  have hG : @Measurable _ _ ((‹MeasurableSpace X›.prod ‹MeasurableSpace X›).prod (Aug a t)) _ G :=
    (measurable_const.max hg).ennreal_ofReal
  refine ⟨G,hG,?_⟩
  intro x y
  filter_upwards [(hgp (x,y)).trans (hZ (x,y)).symm] with ω hω
  exact congrArg (fun z : ℝ ↦ ENNReal.ofReal (max 0 z)) hω


/-- A chosen jointly interval-measurable representative of the same original white kernel. -/
def kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) : (X × X) × Ω → ℝ≥0∞ :=
  (exists_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat).choose
local notation "G" => kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis

theorem measurable_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (Aug a t)) _ (G a t ha hat) :=
  (exists_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat).choose_spec.1

theorem kernel_ae (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x y : X) :
    (fun ω ↦ G a t ha hat ((x,y),ω)) =ᵐ[P] fun ω ↦ K a t ha hat ((x,y),ω) :=
  (exists_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat).choose_spec.2 x y

theorem measurable_kernel_ambient (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    Measurable (G a t ha hat) :=
  (measurable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat).mono
    (MeasurableSpace.prod_mono le_rfl (@PAM.IndependenceCompletion.augment_le Ω mΩ P _
      (D.supportedSigma (Ioo a t)) (D.supportedSigma_le (Ioo a t)))) le_rfl

/-- Every literal joint white average preserves the original clipped-kernel operator. -/
theorem profile_ae (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (f : X → ℝ≥0∞) (x : X) :
    (fun ω ↦ NonnegativeKernelOperator.apply μ (G a t ha hat) f (x,ω)) =ᵐ[P]
      (fun ω ↦ NonnegativeKernelOperator.apply μ (K a t ha hat) f (x,ω)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact KernelAverageCongruence.average_ae μ P (G a t ha hat) (K a t ha hat)
    (measurable_kernel_ambient μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat)
    (WhiteNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu
      D basis a t ha hat) x
    (kernel_ae μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a t ha hat x)
    (fun q ↦ f q.1)

end BCCK.WhiteIntervalJointVersion
