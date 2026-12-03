module
public import BCCK.IndependentKernelConditional
public import BCCK.KernelFlowVersion

/-! Original conditional identities preserved by fixed-endpoint kernel versions. -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.ActualKernelConditional
open IndependentKernelConditional

variable {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  {m₀ m₁ : MeasurableSpace Ω} (h₀ : m₀ ≤ mΩ) (h₁ : m₁ ≤ mΩ)
  (hi : Indep m₀ m₁ P)
  (K G₀ G₁ R₀ R₁ : (X × X) × Ω → ℝ≥0∞)
  (hK : @Measurable _ _ ((mX.prod mX).prod mΩ) _ K)
  (hG₀ : @Measurable _ _ ((mX.prod mX).prod mΩ) _ G₀)
  (hG₁ : @Measurable _ _ ((mX.prod mX).prod mΩ) _ G₁)
  (hR₀ : @Measurable _ _ ((mX.prod mX).prod m₀) _ R₀)
  (hR₁ : @Measurable _ _ ((mX.prod mX).prod m₁) _ R₁)
  (hae₀ : ∀ x y, (fun ω ↦ R₀ ((x,y),ω)) =ᵐ[P] fun ω ↦ G₀ ((x,y),ω))
  (hae₁ : ∀ x y, (fun ω ↦ R₁ ((x,y),ω)) =ᵐ[P] fun ω ↦ G₁ ((x,y),ω))
  (hFlow : ∀ x y, (fun ω ↦ K ((x,y),ω)) =ᵐ[P]
    fun ω ↦ ∫⁻ z, G₁ ((x,z),ω)*G₀ ((z,y),ω) ∂μ)
  (f : X → ℝ≥0∞) (hf : Measurable f) (x : X)

local notation "U" => NonnegativeKernelOperator.apply μ K f
local notation "V" => NonnegativeKernelOperator.apply μ G₀ f
local notation "W" => NonnegativeKernelOperator.apply μ R₀ f
local notation "A" => ConditionalSpatialMoments.average μ R₁ x W
local notation "H" => fun (k : X → ℝ≥0∞) a ↦ ∫⁻ z, k z * V (z,a) ∂μ
local notation "HR" => fun (k : X → ℝ≥0∞) a ↦ ∫⁻ z, k z * W (z,a) ∂μ

include h₀ hR₀ hG₀ hae₀ hf x in
private theorem weighted_version (k : X → ℝ≥0∞) : HR k =ᵐ[P] H k := by
  let : MeasurableSpace Ω := mΩ
  have hR₀a : Measurable R₀ := hR₀.mono (MeasurableSpace.prod_mono le_rfl h₀) le_rfl
  have hWa := NonnegativeKernelOperator.measurable_apply μ R₀ hR₀a f hf
  have hVa := NonnegativeKernelOperator.measurable_apply μ G₀ hG₀ f hf
  have he (z : X) := KernelAverageCongruence.average_ae μ P R₀ G₀ hR₀a hG₀ z (hae₀ z)
    (fun q : X × Ω ↦ f q.1)
  let J : (X × X) × Ω → ℝ≥0∞ := fun p ↦ k p.1.2
  exact KernelAverageCongruence.input_ae μ P J x W V hWa hVa he

include h₀ h₁ hi hK hG₀ hG₁ hR₀ hR₁ hae₀ hae₁ hFlow hf in
set_option maxHeartbeats 1400000 in
/-- Original real conditional means in both directions, and the conditional Jensen and smoothing inputs. -/
theorem conditional (k₀ : X → X → ℝ≥0∞) (hk₀ : Measurable (Function.uncurry k₀))
    (k₁ : X → ℝ≥0∞)
    (hm₀ : ∀ z y, (∫⁻ ω, R₀ ((z,y),ω) ∂P) = k₀ z y)
    (hm₁ : ∀ z, (∫⁻ ω, R₁ ((x,z),ω) ∂P) = k₁ z)
    (B : X → ℝ≥0∞) (hB : Measurable B) (hB₀ : ∀ z, B z ≠ 0) (hBtop : ∀ z, B z ≠ ⊤)
    (q : ℝ) (hq : 1 ≤ q) (hBq : ∀ z, (∫⁻ ω, R₁ ((x,z),ω)^q ∂P) ≤ B z ^ q)
    (hfin : (∫⁻ ω, U (x,ω) ∂P) ≠ ⊤)
    (hfinq : (∫⁻ ω, U (x,ω)^q ∂P) ≠ ⊤) :
    Integrable (fun ω ↦ (U (x,ω)).toReal) P ∧
    Integrable (fun ω ↦ (U (x,ω)).toReal^q) P ∧
    (P[fun ω ↦ (U (x,ω)).toReal | m₀] =ᵐ[P] fun ω ↦ (H k₁ ω).toReal) ∧
    (P[fun ω ↦ (U (x,ω)).toReal | m₁] =ᵐ[P]
      fun ω ↦ (NonnegativeKernelOperator.apply μ G₁ (fun z ↦ ∫⁻ y, k₀ z y * f y ∂μ) (x,ω)).toReal) ∧
    ((fun ω ↦ (H k₁ ω).toReal^q) ≤ᵐ[P] P[fun ω ↦ (U (x,ω)).toReal^q | m₀]) ∧
    ((fun ω ↦ ENNReal.ofReal (P[fun ω ↦ (U (x,ω)).toReal^q | m₀] ω)) ≤ᵐ[P]
      fun ω ↦ (H B ω)^q) := by
  let : MeasurableSpace Ω := mΩ
  have hR₀a : Measurable R₀ := hR₀.mono (MeasurableSpace.prod_mono le_rfl h₀) le_rfl
  have hR₁a : Measurable R₁ := hR₁.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hU : Measurable (fun ω ↦ U (x,ω)) :=
    (NonnegativeKernelOperator.measurable_apply μ K hK f hf).comp (measurable_const.prodMk measurable_id)
  have he : (fun ω ↦ U (x,ω)) =ᵐ[P] fun ω ↦ A (ω,ω) :=
    KernelFlowVersion.profile μ P K G₁ G₀ K R₁ R₀ hG₁ hG₀ hK hR₁a hR₀a
      (fun _ _ ↦ .rfl) hae₁ hae₀ hFlow f hf x
  have hein : (∫⁻ ω, A (ω,ω) ∂P) ≠ ⊤ := (lintegral_congr_ae he) ▸ hfin
  have heinq : (∫⁻ ω, A (ω,ω)^q ∂P) ≠ ⊤ :=
    (lintegral_congr_ae (he.mono (fun _ h ↦ congrArg (· ^ q) h))) ▸ hfinq
  have heR := he.mono (fun _ h ↦ congrArg ENNReal.toReal h)
  have heRq := he.mono (fun _ h ↦ congrArg (fun u : ℝ≥0∞ ↦ u.toReal^q) h)
  have hC₀ := condExp_congr_ae (m := m₀) heR
  have hC₁ := condExp_congr_ae (m := m₁) heR
  have hCq := condExp_congr_ae (m := m₀) heRq
  have hW₁ := weighted_version μ P h₀ G₀ R₀ hG₀ hR₀ hae₀ f hf x k₁
  have hWB := weighted_version μ P h₀ G₀ R₀ hG₀ hR₀ hae₀ f hf x B
  let f₀ : X → ℝ≥0∞ := fun z ↦ ∫⁻ y, k₀ z y * f y ∂μ
  have hf₀ : Measurable f₀ :=
    (hk₀.mul (hf.comp measurable_snd)).lintegral_prod_right'
  have hW₀ : (fun ω ↦ NonnegativeKernelOperator.apply μ R₁ f₀ (x,ω)) =ᵐ[P]
      fun ω ↦ NonnegativeKernelOperator.apply μ G₁ f₀ (x,ω) :=
    KernelAverageCongruence.average_ae μ P R₁ G₁ hR₁a hG₁ x (hae₁ x) (fun q : X × Ω ↦ f₀ q.1)
  refine ⟨integrable_toReal_of_lintegral_ne_top hU.aemeasurable hfin, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ENNReal.toReal_rpow] using
      integrable_toReal_of_lintegral_ne_top (hU.pow_const q).aemeasurable hfinq
  · exact hC₀.trans ((condExp_second_of_first μ P h₀ h₁ hi R₀ R₁ hR₀ hR₁ f hf x k₁ hm₁ hein).trans
      (hW₁.mono (fun _ h ↦ congrArg ENNReal.toReal h)))
  · exact hC₁.trans ((condExp_first_of_second μ P h₀ h₁ hi R₀ R₁ hR₀ hR₁ f hf x k₀ hm₀ hein).trans
      (hW₀.mono (fun _ h ↦ congrArg ENNReal.toReal h)))
  · filter_upwards [conditional_jensen_second μ P h₀ h₁ hi R₀ R₁ hR₀ hR₁ f hf x k₁ hm₁ q hq heinq,
      hCq, hW₁] with ω hJ hC hW
    simpa only [hC, ← hW] using hJ
  · filter_upwards [conditional_upper_second μ P h₀ h₁ hi R₀ R₁ hR₀ hR₁ f hf x B hB hB₀ hBtop q hq hBq heinq,
      hCq, hWB] with ω hU hC hW
    simpa only [hC, ← hW] using hU

end BCCK.ActualKernelConditional
