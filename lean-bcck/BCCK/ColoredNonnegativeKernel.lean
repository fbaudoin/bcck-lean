module
public import BCCK.ColoredEndpointPositivity
public import BCCK.NonnegativeKernelOperator

/-! # Original colored positive kernels and their exact extended averaging laws -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredNonnegativeKernel
open FundamentalWhiteJoint

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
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
local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "Shift" => fun b hb ↦ IsonormalTimeTransport.data D (J b hb)
local notation "ZF" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "Zpos" => ColoredEndpointPositivity.nonnegative μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

/-- The actual source nonnegative kernel regarded as an extended nonnegative density. -/
def kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (q : (X × X) × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (Zpos a ha (⟨(t-a,q.1),sub_pos.mpr hat⟩,q.2))
local notation "K" => kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem measurable_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) : Measurable (K a t ha hat) :=
  ((ColoredEndpointPositivity.measurable_nonnegative μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis a ha).comp (by fun_prop)).ennreal_ofReal

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The original nonnegative version has the exact heat mean at every fixed spatial pair. -/
theorem mean_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x y : X) :
    (∫⁻ ω, K a t ha hat ((x,y),ω) ∂P) = ENNReal.ofReal (p (t-a) x y) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let b : Parameter X := ⟨(t-a,(x,y)),sub_pos.mpr hat⟩
  obtain ⟨_,_,_,_,hMom⟩ := FundamentalColoredInterval.moment μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 1 le_rfl
  have hI := (hMom a ha b).1.integrable (by simp)
  have he := ColoredEndpointPositivity.nonnegative_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a (t-a) ha b.property x y
  change (∫⁻ ω, ENNReal.ofReal (Zpos a ha (b,ω)) ∂P) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.congr he.symm)
    (ae_of_all _ (fun _ ↦ le_max_left _ _))]
  exact congrArg ENNReal.ofReal ((integral_congr_ae he).trans
    (FundamentalColoredInterval.mean μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a ha b))

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The nonnegative source version preserves literal kernel composition at every fixed pair. -/
theorem compose_kernel (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t) (x y : X) :
    (fun ω ↦ K a t ha (hab.trans hbt) ((x,y),ω)) =ᵐ[P]
      (fun ω ↦ ∫⁻ z, K b t (ha.trans hab.le) hbt ((x,z),ω) * K a b ha hab ((z,y),ω) ∂μ) := by
  let e : ℝ≥0 := ⟨b-a,(sub_pos.mpr hab).le⟩
  let l : ℝ≥0 := ⟨t-b,(sub_pos.mpr hbt).le⟩
  have he : 0 < (e:ℝ) := sub_pos.mpr hab
  have hL : 0 < (l:ℝ) := sub_pos.mpr hbt
  have hRow := FundamentalColoredNonneg.row_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu (Shift b (ha.trans hab.le)) basis l hL x (hstart x)
  have hCol := FundamentalColoredColumnNonneg.column_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu (Shift a ha) basis e he y (hstart y)
  obtain ⟨hInt,hComp⟩ := ColoredCompositionAE.interval μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a b t ha hab hbt x y
  have hFull := ColoredEndpointPositivity.nonnegative_ae μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a (t-a) ha (sub_pos.mpr (hab.trans hbt)) x y
  filter_upwards [hInt,hComp,hFull,hRow,hCol] with ω hi hc' hF hR hC'
  let k₁ : X → ℝ := fun z ↦ Zpos a ha (⟨(b-a,(z,y)),he⟩,ω)
  let k₂ : X → ℝ := fun z ↦ Zpos b (ha.trans hab.le) (⟨(t-b,(x,z)),hL⟩,ω)
  have hEq : (fun z ↦ k₂ z * k₁ z) =ᵐ[μ] (fun z ↦
      ZF b (ha.trans hab.le) (⟨(t-b,(x,z)),hL⟩,ω) * ZF a ha (⟨(b-a,(z,y)),he⟩,ω)) := by
    filter_upwards [hR,hC'] with z hz₁ hz₂
    have h₁ : 0 ≤ ZF b (ha.trans hab.le) (⟨(t-b,(x,z)),hL⟩,ω) := hz₁
    have h₂ : 0 ≤ ZF a ha (⟨(b-a,(z,y)),he⟩,ω) := hz₂
    simp only [k₁,k₂,ColoredEndpointPositivity.nonnegative,max_eq_right h₁,max_eq_right h₂]
  have hi' := hi.congr hEq.symm
  change ENNReal.ofReal (Zpos a ha (⟨(t-a,(x,y)),sub_pos.mpr (hab.trans hbt)⟩,ω)) =
    ∫⁻ z, ENNReal.ofReal (k₂ z) * ENNReal.ofReal (k₁ z) ∂μ
  rw [hF,hc',← integral_congr_ae hEq]
  rw [ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (fun _ ↦
    mul_nonneg (le_max_left _ _) (le_max_left _ _)))]
  exact lintegral_congr (fun _ ↦ ENNReal.ofReal_mul (le_max_left _ _))

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Exact heat action on every nonnegative measurable profile on the original space. -/
theorem mean_profile (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    (∫⁻ ω, NonnegativeKernelOperator.apply μ (K a t ha hat) f (x,ω) ∂P) =
      ∫⁻ y, ENNReal.ofReal (p (t-a) x y) * f y ∂μ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact NonnegativeKernelOperator.mean μ P _ (measurable_kernel μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a t ha hat) (fun x y ↦ ENNReal.ofReal (p (t-a) x y)) x
    (mean_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu
      D basis a t ha hat x) f hf

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Actual extended nonnegative colored-noise operators compose on the original probability space. -/
theorem compose_profile (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    (fun ω ↦ NonnegativeKernelOperator.apply μ (K a t ha (hab.trans hbt)) f (x,ω)) =ᵐ[P]
      (fun ω ↦ ∫⁻ z, K b t (ha.trans hab.le) hbt ((x,z),ω) *
        NonnegativeKernelOperator.apply μ (K a b ha hab) f (z,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let hm := measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
  exact NonnegativeKernelOperator.flow μ P _ _ _ (hm a t ha (hab.trans hbt)) (hm a b ha hab)
    (hm b t (ha.trans hab.le) hbt) f hf x
    (compose_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu
      D basis a b t ha hab hbt x)
end BCCK.ColoredNonnegativeKernel
