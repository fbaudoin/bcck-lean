module
public import BCCK.RawIntervalJointVersion
public import BCCK.ColoredSupportedEndpointTerms
public import BCCK.ColoredNonnegativeKernel

/-! Joint versions of the original colored endpoint fields on the literal interval noise. -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredRawIntervalVersion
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
local notation "M" => fun a t ↦ D.supportedSigma (Ioo a t)
local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "V" => fun d ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis
local notation "I" => fun d ↦ FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis

private def parameter (a t : ℝ) (hat : a < t) (q : X × X) : Parameter X :=
  ⟨(t-a,q),sub_pos.mpr hat⟩

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_parameter (a t : ℝ) (hat : a < t) :
    Measurable (parameter (X := X) a t hat) :=
  (measurable_const.prodMk measurable_id).subtype_mk

/-- Each original Wiener coefficient has a joint raw interval-noise representative. -/
theorem exists_term_version (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (n : ℕ) :
    ∃ g : (X × X) × Ω → ℝ,
      @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (M a t)) _ g ∧
      ∀ x y, (fun ω ↦ g ((x,y),ω)) =ᵐ[P] I (D' (J a ha)) n (t-a) (sub_pos.mpr hat) x y := by
  let d := D' (J a ha)
  let v := fun q : Parameter X ↦ I d n q.val.1 q.property q.val.2.1 q.val.2.2
  let B := parameter (X := X) a t hat
  have hv : StronglyMeasurable (v ∘ B) :=
    (FundamentalColoredJoint.stronglyMeasurable_term μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis n).comp_measurable
      (measurable_parameter a t hat)
  have hmem (q : X × X) : (v ∘ B) q ∈ lpMeas ℝ ℝ (M a t) 2 P := by
    have h := ColoredSupportedEndpointTerms.shifted_mem μ p heat β r dw c C hc hC γ hγ h2γr hD hu
      D basis a ha n (t-a) (sub_pos.mpr hat) q.1 q.2
    rwa [show a+(t-a)=t by ring] at h
  obtain ⟨g,hg,hgae⟩ := RawIntervalJointVersion.of_supported_classes P (M a t)
    (D.supportedSigma_le _) (v ∘ B) hv hmem
  exact ⟨g,hg,fun x y ↦ hgae (x,y)⟩


/-- The full original signed endpoint field has a joint raw interval-noise version. -/
theorem exists_real_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    ∃ g : (X × X) × Ω → ℝ,
      @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (M a t)) _ g ∧
      ∀ x y, (fun ω ↦ g ((x,y),ω)) =ᵐ[P]
        fun ω ↦ Z a ha (⟨(t-a,(x,y)),sub_pos.mpr hat⟩,ω) := by
  let d := D' (J a ha)
  let v := fun q : Parameter X ↦ V d q.val.1 q.property q.val.2.1 q.val.2.2
  let B := parameter (X := X) a t hat
  have hv : StronglyMeasurable (v ∘ B) :=
    (FundamentalColoredJoint.stronglyMeasurable_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis).comp_measurable
      (measurable_parameter a t hat)
  have hmem (q : X × X) : (v ∘ B) q ∈ lpMeas ℝ ℝ (M a t) 2 P := by
    have h := ColoredSupportedEndpointTerms.value_shifted_mem μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis a ha (t-a) (sub_pos.mpr hat) q.1 q.2
    rwa [show a+(t-a)=t by ring] at h
  obtain ⟨g,hg,hgae⟩ := RawIntervalJointVersion.of_supported_classes P (M a t)
    (D.supportedSigma_le _) (v ∘ B) hv hmem
  refine ⟨g,hg,fun x y ↦ (hgae (x,y)).trans ?_⟩
  exact (FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis (B (x,y))).symm

/-- A nonnegative jointly measurable raw version on the original deterministic interval. -/
theorem exists_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    ∃ g : (X × X) × Ω → ℝ≥0∞,
      @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (M a t)) _ g ∧
      (∀ q, g q < ⊤) ∧
      ∀ x y, (fun ω ↦ g ((x,y),ω)) =ᵐ[P] fun ω ↦ K a t ha hat ((x,y),ω) := by
  obtain ⟨g,hg,hgae⟩ := exists_real_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat
  refine ⟨fun q ↦ ENNReal.ofReal (max 0 (g q)), (measurable_const.max hg).ennreal_ofReal,
    fun q ↦ ENNReal.ofReal_lt_top, fun x y ↦ ?_⟩
  filter_upwards [hgae x y] with ω hω
  exact congrArg (fun u : ℝ ↦ ENNReal.ofReal (max 0 u)) hω

end BCCK.ColoredRawIntervalVersion
