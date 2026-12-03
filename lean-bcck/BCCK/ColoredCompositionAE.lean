module
public import BCCK.ColoredCompositionSeries
public import BCCK.TemporalShiftComposition
public import BCCK.FundamentalColoredInterval

/-! # Original colored fixed-pair stochastic flow on the same sample law

The actual all-degree original L² composition is read through the same jointly
measurable endpoint fields. Genuine independent product-section Fubini proves
samplewise spatial integrability and the original fixed-pair flow identity.
Actual isometric time-shift composition gives every deterministic original
interval, without a new noise law or a target flow premise. Each statement
is a fixed-parameter almost-everywhere assertion, not a common null event for
all parameters or an arbitrary-competitor classification theorem.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCompositionAE
open FundamentalWhiteJoint

private theorem continuous_product_apply {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (h : Indep m₁ m₂ P)
    (u : @lpMeas Ω ℝ ℝ _ _ _ m₁ m₀ 2 P) (v : @lpMeas Ω ℝ ℝ _ _ _ m₂ m₀ 2 P) :
    @IndependentLpSubspaces.continuousBilinear Ω m₀ P m₁ m₂ h u v =
      @IndependentLpSubspaces.product Ω m₀ P m₁ m₂ h u v := rfl

private theorem readout {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F G : Lp ℝ 2 P) (f g : Ω → ℝ) (hF : f =ᵐ[P] F) (he : F = G)
    (hG : (G : Ω → ℝ) =ᵐ[P] g) : f =ᵐ[P] g :=
  hF.trans ((congrArg (fun v : Lp ℝ 2 P ↦ (v : Ω → ℝ)) he).eventuallyEq.trans hG)

private theorem swap_readout {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure X) (P : Measure Ω) (F : Ω → ℝ) (f g : X × Ω → ℝ)
    (hI : ∀ᵐ ω ∂P, Integrable (fun z ↦ f (z,ω)*g (z,ω)) μ)
    (hF : F =ᵐ[P] fun ω ↦ ∫ z, f (z,ω)*g (z,ω) ∂μ) :
    (∀ᵐ ω ∂P, Integrable (fun z ↦ g (z,ω)*f (z,ω)) μ) ∧
      F =ᵐ[P] fun ω ↦ ∫ z, g (z,ω)*f (z,ω) ∂μ := by
  constructor
  · filter_upwards [hI] with ω hω
    exact hω.congr (Filter.Eventually.of_forall (fun z ↦ mul_comm _ _))
  · filter_upwards [hF] with ω hω
    exact hω.trans (integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ mul_comm _ _)))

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
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p
    heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p
    heat.measurable)))
local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "Shift" => fun (b : ℝ) (hb : 0 ≤ b) ↦ IsonormalTimeTransport.data D (J b hb)
local notation "Z" => fun d ↦ FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ
  h2γr hD hl hu d basis
local notation "ZF" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD
  hl hu D basis

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The original jointly measurable zero-start field composes at any deterministic interior split.
  -/
theorem initial (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    (∀ᵐ ω ∂P, Integrable (fun z ↦ Z (Shift a ha.le) (⟨(T-a,(x,z)),sub_pos.mpr haT⟩,ω) *
      Z D (⟨(a,(z,y)),ha⟩,ω)) μ) ∧
    (fun ω ↦ Z D (⟨(T,(x,y)),ha.trans haT⟩,ω)) =ᵐ[P]
      (fun ω ↦ ∫ z, Z (Shift a ha.le) (⟨(T-a,(x,z)),sub_pos.mpr haT⟩,ω) *
        Z D (⟨(a,(z,y)),ha⟩,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let v := ColoredSplitSupportedSeries.earlyValue μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis a ha y
  let w := ColoredSplitSupportedSeries.lateValue μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis a T ha haT x
  let f : X × Ω → ℝ := fun q ↦ Z D (⟨(a,(q.1,y)),ha⟩,q.2)
  let g : X × Ω → ℝ := fun q ↦ Z (Shift a ha.le) (⟨(T-a,(x,q.1)),sub_pos.mpr haT⟩,q.2)
  have mf : Measurable f := (FundamentalColoredJoint.measurable_field μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis).comp (by fun_prop)
  have mg : Measurable g := (FundamentalColoredJoint.measurable_field μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu (Shift a ha.le) basis).comp (by fun_prop)
  obtain ⟨mv,mw⟩ := ColoredCompositionSeries.stronglyMeasurable_values μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a T ha haT x y
  have hnorm := ColoredCompositionSeries.norm_values_integrable μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a T ha haT x y
  have hf (z : X) : (fun ω ↦ f (z,ω)) =ᵐ[P] (v z).val :=
    FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      ⟨(a,(z,y)),ha⟩
  have hg (z : X) : (fun ω ↦ g (z,ω)) =ᵐ[P] (w z).val :=
    FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu (Shift a
      ha.le) basis
      ⟨(T-a,(x,z)),sub_pos.mpr haT⟩
  have ⟨hint,hrep⟩ := IndependentSectionProduct.integral_ae μ P
    (D.supportedSigma (Ioo 0 a)) (D.supportedSigma (Ioo a (a+(T-a))))
    (ColoredSplitCoefficientProduct.independent D a T) v w mv mw f g mf mg hnorm hf hg
  have hClass := ColoredCompositionSeries.value_eq_integral μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a T ha haT x y
  have hVal := FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D
    basis
    ⟨(T,(x,y)),ha.trans haT⟩
  simp_rw [continuous_product_apply] at hClass
  have he := readout P _ _ _ _ hVal hClass hrep
  exact swap_readout μ P _ f g hint he

/-- Translation of the same original noise gives composition at every original deterministic
  interval. -/
theorem interval (b a T : ℝ) (hb : 0 ≤ b) (ha : b < a) (hT : a < T) (x y : X) :
    (∀ᵐ ω ∂P, Integrable (fun z ↦ ZF a (hb.trans ha.le) (⟨(T-a,(x,z)),sub_pos.mpr hT⟩,ω) *
      ZF b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω)) μ) ∧
    (fun ω ↦ ZF b hb (⟨(T-b,(x,y)),sub_pos.mpr (ha.trans hT)⟩,ω)) =ᵐ[P]
      (fun ω ↦ ∫ z, ZF a (hb.trans ha.le) (⟨(T-a,(x,z)),sub_pos.mpr hT⟩,ω) *
        ZF b hb (⟨(a-b,(z,y)),sub_pos.mpr ha⟩,ω) ∂μ) := by
  have ha0 : 0 < a-b := sub_pos.mpr ha
  have hT0 : a-b < T-b := sub_lt_sub_right hT b
  have h := initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu (Shift b hb) basis
    (a-b) (T-b) ha0 hT0 x y
  have hs := TemporalShiftComposition.data_shift_add D b (a-b) hb ha0.le
  have hs' : IsonormalTimeTransport.data (Shift b hb) (J (a-b) ha0.le) = Shift a (hb.trans ha.le)
    := by
    refine hs.trans ?_
    have hEq : b+(a-b) = a := by ring
    have hShift : ∀ {u v : ℝ}, u = v → ∀ (hu : 0 ≤ u) (hv : 0 ≤ v), J u hu = J v hv := by
      intro u v h hu hv
      subst v
      rfl
    exact congrArg (IsonormalTimeTransport.data D) (hShift hEq (add_nonneg hb ha0.le) (hb.trans
      ha.le))
  have hEq : T-b-(a-b) = T-a := by ring
  simp only [FundamentalColoredInterval.field]
  simpa only [hs',hEq] using h
end BCCK.ColoredCompositionAE
