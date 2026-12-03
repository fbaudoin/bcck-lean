module
public import BCCK.FundamentalColoredInterval
public import BCCK.ColoredSupportedEndpointTerms
public import BCCK.CoarserKernelProfile

/-! # An original positive-order kernel measurable in its completed interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredIntervalJointVersion
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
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

local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "D'" => IsonormalTimeTransport.data D
local notation "Aug" => fun a b ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a b)) P


local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

/-- The joint realization retains each original endpoint, in the same sample space and
the completed sigma algebra of its deterministic interval. -/
theorem exists_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    ∃ G : (X × X) × Ω → ℝ,
      @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (Aug a t)) _ G ∧
      ∀ x y, (fun ω ↦ G ((x,y),ω)) =ᵐ[P]
        fun ω ↦ Z a ha (⟨(t-a,(x,y)),sub_pos.mpr hat⟩,ω) := by
  let b : X × X → Parameter X := fun q ↦ ⟨(t-a,q),sub_pos.mpr hat⟩
  have hb : Measurable b := (measurable_const.prodMk measurable_id).subtype_mk
  let d := D' (J a ha)
  let v := fun q : Parameter X ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC
    γ hγ h2γr hD hu d basis q.val.1 q.property q.val.2.1 q.val.2.2
  have hv : StronglyMeasurable (v ∘ b) :=
    (FundamentalColoredJoint.stronglyMeasurable_value μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu d basis).comp_measurable hb
  let : Fact (D.supportedSigma (Ioo a t) ≤ mΩ) := ⟨D.supportedSigma_le (Ioo a t)⟩
  have hlp (q : X × X) : (v ∘ b) q ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo a t)) 2 P := by
    have h := ColoredSupportedEndpointTerms.value_shifted_mem μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis a ha (t-a) (sub_pos.mpr hat) q.1 q.2
    rwa [show a+(t-a)=t by ring] at h
  have hAm (q : X × X) : AEStronglyMeasurable[Aug a t] ((v ∘ b) q : Ω → ℝ) P :=
    (mem_lpMeas_iff_aestronglyMeasurable.mp (hlp q)).mono
      (PAM.IndependenceCompletion.le_augment (D.supportedSigma (Ioo a t)))
  have hm : Aug a t ≤ mΩ := @PAM.IndependenceCompletion.augment_le Ω mΩ P _
    (D.supportedSigma (Ioo a t)) (D.supportedSigma_le (Ioo a t))
  obtain ⟨G,hG,hGae⟩ := CoarserKernelProfile.exists_joint_version P (Aug a t) hm (v ∘ b) hv hAm
  refine ⟨G,hG,fun x y ↦ (hGae (x,y)).trans ?_⟩
  exact (FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu d basis (b (x,y))).symm
end BCCK.ColoredIntervalJointVersion
