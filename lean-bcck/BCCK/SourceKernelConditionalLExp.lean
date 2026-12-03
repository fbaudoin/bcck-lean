module
public import BCCK.IndependentSigmaConditional
public import BCCK.MiddleKernelJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! Conditional expectation of the actual independent split, allowing infinite moments. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.SourceKernelConditionalLExp

variable {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hi : Indep m₁ m₂ P)

include h₁ h₂ hi in
theorem diagonal (F : Ω × Ω → ℝ≥0∞) (hF : @Measurable _ _ (m₁.prod m₂) _ F) :
    P⁻[fun a ↦ F (a,a) | m₁] =ᵐ[P] (fun a ↦ ∫⁻ b, F (a,b) ∂P) := by
  let : MeasurableSpace Ω := mΩ
  exact (ae_eq_condLExp h₁ P _
    (IndependentSigmaConditional.measurable_rightMean P h₂ F hF)
    (IndependentSigmaConditional.setLIntegral_rightMean P h₁ h₂ hi F hF)).symm

variable (K : (X × X) × Ω → ℝ≥0∞) (hK : @Measurable _ _ ((mX.prod mX).prod m₂) _ K)
  (f : X × Ω → ℝ≥0∞) (hf : @Measurable _ _ (mX.prod m₁) _ f)

include h₁ h₂ hi hK hf in
theorem upper (x : X) (H : X → ℝ≥0∞) (hH : Measurable H)
    (h0 : ∀ y, H y ≠ 0) (htop : ∀ y, H y ≠ ⊤) (q : ℝ) (hq : 1 ≤ q)
    (hMom : ∀ y, (∫⁻ ω, K ((x,y),ω)^q ∂P) ≤ H y ^ q) :
    P⁻[fun ω ↦ ConditionalSpatialMoments.average μ K x f (ω,ω)^q | m₁] ≤ᵐ[P]
      (fun ω ↦ (∫⁻ y, H y * f (y,ω) ∂μ)^q) := by
  let : MeasurableSpace Ω := mΩ
  let F := fun w ↦ ConditionalSpatialMoments.average μ K x f w ^ q
  have hF : @Measurable _ _ (m₁.prod m₂) _ F :=
    (@ConditionalSpatialMoments.measurable_average X Ω Ω mX m₁ m₂ μ _ K hK x f hf).pow_const _
  have hKa : Measurable K := hK.mono (MeasurableSpace.prod_mono le_rfl h₂) le_rfl
  exact (diagonal P h₁ h₂ hi F hF).le.trans (Filter.Eventually.of_forall fun ω ↦
    PositiveIntegralMoment.kernel_moment μ P q hq K hKa x H (fun y ↦ f (y,ω)) hH
      (hf.comp (measurable_id.prodMk measurable_const)) h0 htop hMom)

include h₁ h₂ hi hK hf in
theorem middle (g : X × Ω → ℝ≥0∞) (hg : @Measurable _ _ (mX.prod m₁) _ g)
    (p : X → X → ℝ≥0∞) (hMean : ∀ z y, (∫⁻ ω, K ((z,y),ω) ∂P) = p z y) :
    P⁻[fun ω ↦ MiddleKernelJensen.nested μ K g f (ω,ω) | m₁] =ᵐ[P]
      (fun ω ↦ ∫⁻ z, g (z,ω) * (∫⁻ y, p z y * f (y,ω) ∂μ) ∂μ) := by
  let : MeasurableSpace Ω := mΩ
  let F := MiddleKernelJensen.nested μ K g f
  have hF : @Measurable _ _ (m₁.prod m₂) _ F :=
    @MiddleKernelJensen.measurable_nested X Ω Ω mX m₁ m₂ μ _ K hK g f hg hf
  refine (diagonal P h₁ h₂ hi F hF).trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hrow : @Measurable Ω _ m₂ _ (fun b ↦ F (ω,b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hKrow (z y : X) : @Measurable Ω _ m₂ _ (fun b ↦ K ((z,y),b)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ b, F (ω,b) ∂P) = _
  rw [← lintegral_trim h₂ hrow]
  let : @IsProbabilityMeasure Ω m₂ (P.trim h₂) :=
    ⟨(trim_measurableSet_eq h₂ MeasurableSet.univ).trans measure_univ⟩
  exact @MiddleKernelJensen.mean X Ω Ω mX m₁ m₂ μ _ (P.trim h₂) _ K hK g f hg hf p
    (fun z y ↦ (lintegral_trim h₂ (hKrow z y)).trans (hMean z y)) ω

omit [SFinite μ] in
theorem rank_one (p : X → X → ℝ≥0∞) (g : X × Ω → ℝ≥0∞) (v : X → ℝ≥0∞)
    (hg : @Measurable _ _ (mX.prod mΩ) _ g) (hf : @Measurable _ _ (mX.prod mΩ) _ f) (hv : Measurable v)
    (c : ℝ≥0∞) (hm : ∀ z y, c * v z * v y ≤ p z y) (ω : Ω) :
    c * (∫⁻ z, g (z,ω) * v z ∂μ) * (∫⁻ y, v y * f (y,ω) ∂μ) ≤
      ∫⁻ z, g (z,ω) * (∫⁻ y, p z y * f (y,ω) ∂μ) ∂μ := by
  have hV : Measurable (fun y ↦ v y * f (y,ω)) :=
    hv.mul (hf.comp (measurable_id.prodMk measurable_const))
  have hG : Measurable (fun z ↦ g (z,ω) * v z) :=
    (hg.comp (measurable_id.prodMk measurable_const)).mul hv
  let B := ∫⁻ y, v y*f (y,ω) ∂μ
  have hs (z : X) : c*v z*B ≤ ∫⁻ y, p z y*f (y,ω) ∂μ := by
    rw [← lintegral_const_mul (c*v z) hV]
    exact lintegral_mono fun y ↦ by
      rw [← mul_assoc]
      exact mul_le_mul' (hm z y) le_rfl
  change c * (∫⁻ z, g (z,ω)*v z ∂μ) * B ≤ _
  rw [mul_comm c, mul_assoc, ← lintegral_mul_const (c*B) hG]
  exact lintegral_mono fun z ↦ by
    have e : g (z,ω) * v z * (c*B) = g (z,ω) * (c*v z*B) := by ac_rfl
    rw [e]
    exact mul_le_mul' le_rfl (hs z)

end BCCK.SourceKernelConditionalLExp
