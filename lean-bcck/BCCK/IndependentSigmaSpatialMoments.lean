module
public import BCCK.IndependentSigmaTonelli
public import BCCK.ConditionalSpatialMoments

/-! # Spatial moment comparisons on the same original independent time sigma algebras -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentSigmaSpatialMoments

variable {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hi : Indep m₁ m₂ P)
  (K : (X × X) × Ω → ℝ≥0∞) (hK : @Measurable _ _ ((mX.prod mX).prod m₂) _ K) (x : X)
  (f : X × Ω → ℝ≥0∞) (hf : @Measurable _ _ (mX.prod m₁) _ f)

local notation "A" => @ConditionalSpatialMoments.average X Ω Ω mX μ K x f
local notation "P₁" => P.trim h₁
local notation "P₂" => P.trim h₂

include hi hK hf in
/-- The same original diagonal integral equals the genuine independent product integral. -/
theorem diagonal (q : ℝ) :
    (∫⁻ ω, A (ω,ω) ^ q ∂P) =
      @lintegral (Ω × Ω) (m₁.prod m₂) (@Measure.prod Ω Ω m₁ m₂ P₁ P₂)
        (fun z ↦ A z ^ q) := by
  have hA : @Measurable _ _ (m₁.prod m₂) _ (fun z ↦ A z ^ q) :=
    (@ConditionalSpatialMoments.measurable_average X Ω Ω mX m₁ m₂ μ _ K hK x f hf).pow_const q
  have hd := @IndependentSigmaTonelli.lintegral_diag Ω mΩ P _ m₁ m₂ h₁ h₂ hi
    (fun z ↦ A z ^ q) hA
  have hp := @lintegral_prod Ω Ω m₁ m₂ P₁ P₂ _ (fun z ↦ A z ^ q)
    (@Measurable.aemeasurable _ _ (m₁.prod m₂) _ _ _ hA)
  exact hd.trans hp.symm

include hK in
omit [IsProbabilityMeasure P] in
private theorem section_trim (y : X) (q : ℝ) :
    @lintegral Ω m₂ P₂ (fun ω ↦ K ((x,y),ω) ^ q) =
      ∫⁻ ω, K ((x,y),ω) ^ q ∂P := by
  have hh : @Measurable Ω _ m₂ _ (fun ω ↦ K ((x,y),ω) ^ q) :=
    (hK.comp (measurable_const.prodMk (measurable_id : @Measurable Ω Ω m₂ m₂ id))).pow_const q
  exact @lintegral_trim Ω m₂ mΩ P h₂ _ hh

include hf in
omit [IsProbabilityMeasure P] in
private theorem weight_trim (H : X → ℝ≥0∞) (hH : Measurable H) (q : ℝ) :
    @lintegral Ω m₁ P₁ (fun ω ↦ (∫⁻ y, H y * f (y,ω) ∂μ) ^ q) =
      ∫⁻ ω, (∫⁻ y, H y * f (y,ω) ∂μ) ^ q ∂P := by
  have hh : @Measurable _ _ (m₁.prod mX) _ (fun z : Ω × X ↦ H z.2 * f (z.2,z.1)) :=
    (hH.comp measurable_snd).mul (hf.comp measurable_swap)
  exact @lintegral_trim Ω m₁ mΩ P h₁ _ (hh.lintegral_prod_right'.pow_const q)

private theorem probability_trim : @IsProbabilityMeasure Ω m₂ P₂ :=
  ⟨(@trim_measurableSet_eq Ω m₂ mΩ P Set.univ h₂ MeasurableSet.univ).trans measure_univ⟩

include h₁ h₂ hi hK hf in
/-- Replacing the independent original kernel by its mean gives the source moment comparison. -/
theorem lower (p : X → X → ℝ≥0∞) (hp : Measurable (p x))
    (hm : ∀ y, (∫⁻ ω, K ((x,y),ω) ∂P) = p x y) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (∫⁻ y, p x y * f (y,ω) ∂μ) ^ q ∂P) ≤
      ∫⁻ ω, A (ω,ω) ^ q ∂P := by
  have hm₂ (y : X) : @lintegral Ω m₂ P₂ (fun ω ↦ K ((x,y),ω)) = p x y := by
    have hs := @section_trim X Ω mX mΩ P m₂ h₂ K hK x y 1
    simpa only [ENNReal.rpow_one] using hs.trans (by simpa only [ENNReal.rpow_one] using hm y)
  have hl := @ConditionalSpatialMoments.lower X Ω Ω mX m₁ m₂ μ _ P₁ P₂
    (@probability_trim Ω mΩ P _ m₂ h₂) K hK x f hf p hm₂ q hq
  exact (((@weight_trim X Ω mX mΩ μ _ P m₁ h₁ f hf (p x) hp q).symm).le.trans hl).trans
    (@diagonal X Ω mX mΩ μ _ P _ m₁ m₂ h₁ h₂ hi K hK x f hf q).symm.le

include h₁ h₂ hi hK hf in
/-- Independent original profile data retain the exact spatial heat smoothing upper bound. -/
theorem upper (H : X → ℝ≥0∞) (hH : Measurable H)
    (hH₀ : ∀ y, H y ≠ 0) (hHtop : ∀ y, H y ≠ ⊤) (q : ℝ) (hq : 1 ≤ q)
    (h : ∀ y, (∫⁻ ω, K ((x,y),ω) ^ q ∂P) ≤ H y ^ q) :
    (∫⁻ ω, A (ω,ω) ^ q ∂P) ≤
      ∫⁻ ω, (∫⁻ y, H y * f (y,ω) ∂μ) ^ q ∂P := by
  have h₂m (y : X) : @lintegral Ω m₂ P₂ (fun ω ↦ K ((x,y),ω) ^ q) ≤ H y ^ q :=
    (@section_trim X Ω mX mΩ P m₂ h₂ K hK x y q).le.trans (h y)
  have hu := @ConditionalSpatialMoments.upper X Ω Ω mX m₁ m₂ μ _ P₁ P₂
    (@probability_trim Ω mΩ P _ m₂ h₂) K hK x f hf H hH hH₀ hHtop q hq h₂m
  exact ((@diagonal X Ω mX mΩ μ _ P _ m₁ m₂ h₁ h₂ hi K hK x f hf q).le.trans hu).trans
    (@weight_trim X Ω mX mΩ μ _ P m₁ h₁ f hf H hH q).le
end BCCK.IndependentSigmaSpatialMoments
