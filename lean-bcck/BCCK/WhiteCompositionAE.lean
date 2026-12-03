module
public import BCCK.WhiteCompositionSeries
public import BCCK.TemporalShiftComposition

/-! # Original fixed-endpoint white stochastic flow composition on the same probability space -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteCompositionAE
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)
local notation "Shift" => fun (b : ℝ) (hb : 0 ≤ b) ↦ IsonormalTimeTransport.data D (J b hb)
local notation "Z" => fun d ↦ FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu d basis
local notation "ZF" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis

/-- The original jointly measurable zero-start field composes at any deterministic interior split. -/
theorem initial (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    (∀ᵐ ω ∂P, Integrable (fun z ↦ Z (Shift a ha.le) (⟨(T-a,(x,z)),sub_pos.mpr haT⟩,ω) *
      Z D (⟨(a,(z,y)),ha⟩,ω)) μ) ∧
    (fun ω ↦ Z D (⟨(T,(x,y)),ha.trans haT⟩,ω)) =ᵐ[P]
      (fun ω ↦ ∫ z, Z (Shift a ha.le) (⟨(T-a,(x,z)),sub_pos.mpr haT⟩,ω) *
        Z D (⟨(a,(z,y)),ha⟩,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let v := WhiteSplitSupportedSeries.earlyValue μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha y
  let w := WhiteSplitSupportedSeries.lateValue μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x
  let f : X × Ω → ℝ := fun q ↦ Z D (⟨(a,(q.1,y)),ha⟩,q.2)
  let g : X × Ω → ℝ := fun q ↦ Z (Shift a ha.le) (⟨(T-a,(x,q.1)),sub_pos.mpr haT⟩,q.2)
  have mf : Measurable f := (FundamentalWhiteJoint.measurable_field p β μ heat r dw c C
    hdw hc hC hr hr1 hl hu D basis).comp (by fun_prop)
  have mg : Measurable g := (FundamentalWhiteJoint.measurable_field p β μ heat r dw c C
    hdw hc hC hr hr1 hl hu (Shift a ha.le) basis).comp (by fun_prop)
  obtain ⟨mv,mw⟩ := WhiteCompositionSeries.stronglyMeasurable_values μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis a T ha haT x y
  have hnorm := WhiteCompositionSeries.norm_values_integrable μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis a T ha haT x y
  have hf (z : X) : (fun ω ↦ f (z,ω)) =ᵐ[P] (v z).val :=
    FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis ⟨(a,(z,y)),ha⟩
  have hg (z : X) : (fun ω ↦ g (z,ω)) =ᵐ[P] (w z).val :=
    FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu (Shift a ha.le) basis
      ⟨(T-a,(x,z)),sub_pos.mpr haT⟩
  have ⟨hint,hrep⟩ := IndependentSectionProduct.integral_ae μ P
    (D.supportedSigma (Ioo 0 a)) (D.supportedSigma (Ioo a (a+(T-a))))
    (WhiteSplitCoefficientIntegral.independent μ D a T) v w mv mw f g mf mg hnorm hf hg
  have hClass := WhiteCompositionSeries.value_eq_integral μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis a T ha haT x y
  have hVal := FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis
    ⟨(T,(x,y)),ha.trans haT⟩
  refine ⟨hint.mono (fun _ h ↦ by simpa only [f,g,mul_comm] using h),?_⟩
  have he := hVal.trans ((congrArg (fun v : Lp ℝ 2 P ↦ (v : Ω → ℝ)) hClass).eventuallyEq.trans hrep)
  simpa only [f,g,mul_comm] using he

/-- Translation of the same original noise gives composition at every original deterministic interval. -/
theorem interval (b a T : ℝ) (hb : 0 ≤ b) (ha : b < a) (hT : a < T) (x y : X) :
    (∀ᵐ ω ∂P, Integrable (fun z ↦ ZF a (hb.trans ha.le) (⟨(T-a,(x,z)),sub_pos.mpr hT⟩,ω) *
      ZF b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω)) μ) ∧
    (fun ω ↦ ZF b hb (⟨(T-b,(x,y)),sub_pos.mpr (ha.trans hT)⟩,ω)) =ᵐ[P]
      (fun ω ↦ ∫ z, ZF a (hb.trans ha.le) (⟨(T-a,(x,z)),sub_pos.mpr hT⟩,ω) *
        ZF b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω) ∂μ) := by
  have ha0 : 0 < a-b := sub_pos.mpr ha
  have hT0 : a-b < T-b := sub_lt_sub_right hT b
  have h := initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu (Shift b hb) basis
    (a-b) (T-b) ha0 hT0 x y
  have hs := TemporalShiftComposition.data_shift_add D b (a-b) hb ha0.le
  have hs' : IsonormalTimeTransport.data (Shift b hb) (J (a-b) ha0.le) = Shift a (hb.trans ha.le) := by
    refine hs.trans ?_
    have hEq : b+(a-b) = a := by ring
    have hShift : ∀ {u v : ℝ}, u = v → ∀ (hu : 0 ≤ u) (hv : 0 ≤ v), J u hu = J v hv := by
      intro u v h hu hv
      subst v
      rfl
    exact congrArg (IsonormalTimeTransport.data D) (hShift hEq (add_nonneg hb ha0.le) (hb.trans ha.le))
  have hEq : T-b-(a-b) = T-a := by ring
  simp only [FundamentalWhiteInterval.field]
  simpa only [hs',hEq] using h
end BCCK.WhiteCompositionAE
