module
public import BCCK.IndependentSigmaTonelli
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Conditioning an independent split while staying on the original sample space. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentSigmaConditional

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
  {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
  (hi : Indep m₁ m₂ P) (F : Ω × Ω → ℝ≥0∞)
  (hF : @Measurable _ _ (m₁.prod m₂) _ F)

include h₂ hF in
theorem measurable_rightMean :
    @Measurable _ _ m₁ _ (fun a ↦ ∫⁻ b, F (a,b) ∂P) := by
  let : MeasurableSpace Ω := mΩ
  have hrow (a : Ω) : @Measurable _ _ m₂ _ (fun b ↦ F (a,b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have htrim (a : Ω) : (@lintegral Ω m₂ (P.trim h₂) (fun b ↦ F (a,b))) =
      ∫⁻ b, F (a,b) ∂P := @lintegral_trim Ω m₂ mΩ P h₂ _ (hrow a)
  simp_rw [← htrim]
  exact @Measurable.lintegral_prod_right' Ω Ω m₁ m₂ (P.trim h₂) _ F hF

include h₁ h₂ hi hF in
theorem lintegral_rightMean :
    (∫⁻ a, ∫⁻ b, F (a,b) ∂P ∂P) = ∫⁻ a, F (a,a) ∂P := by
  let : MeasurableSpace Ω := mΩ
  have hrow (a : Ω) : @Measurable _ _ m₂ _ (fun b ↦ F (a,b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have htrim (a : Ω) : (@lintegral Ω m₂ (P.trim h₂) (fun b ↦ F (a,b))) =
      ∫⁻ b, F (a,b) ∂P := @lintegral_trim Ω m₂ mΩ P h₂ _ (hrow a)
  have he := IndependentSigmaTonelli.lintegral_diag P h₁ h₂ hi F hF
  simp_rw [htrim] at he
  rw [@lintegral_trim Ω m₁ mΩ P h₁ _ (measurable_rightMean P h₂ F hF)] at he
  exact he.symm

include h₁ h₂ hi hF in
/-- The diagonal and integrated-out version agree over every original conditioning event. -/
theorem setLIntegral_rightMean (S : Set Ω) (hS : MeasurableSet[m₁] S) :
    (∫⁻ a in S, (∫⁻ b, F (a,b) ∂P) ∂P) = ∫⁻ a in S, F (a,a) ∂P := by
  let : MeasurableSpace Ω := mΩ
  let W : Ω × Ω → ℝ≥0∞ := (Prod.fst ⁻¹' S).indicator F
  have hW : @Measurable _ _ (m₁.prod m₂) _ W :=
    hF.indicator (measurable_fst hS)
  have hleft (a : Ω) :
      S.indicator (fun a ↦ ∫⁻ b, F (a,b) ∂P) a = ∫⁻ b, W (a,b) ∂P := by
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha]
      exact lintegral_congr (fun b ↦ (indicator_of_mem (show (a,b) ∈ Prod.fst ⁻¹' S from ha) F).symm)
    · rw [indicator_of_notMem ha]
      have he : (fun b ↦ W (a,b)) = (0 : Ω → ℝ≥0∞) := funext fun b ↦
        indicator_of_notMem (show (a,b) ∉ Prod.fst ⁻¹' S from ha) F
      rw [he]
      change 0 = ∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P
      rw [lintegral_zero]
  have hright (a : Ω) : S.indicator (fun ω ↦ F (ω,ω)) a = W (a,a) := rfl
  rw [← lintegral_indicator (h₁ S hS), ← lintegral_indicator (h₁ S hS)]
  simp_rw [hleft,hright]
  exact lintegral_rightMean P h₁ h₂ hi W hW

include h₁ h₂ hi hF in
/-- The actual real conditional expectation when the diagonal has finite first moment. -/
theorem condExp_diag (hfin : (∫⁻ a, F (a,a) ∂P) ≠ ⊤) :
    P[fun a ↦ (F (a,a)).toReal | m₁] =ᵐ[P] fun a ↦ (∫⁻ b, F (a,b) ∂P).toReal := by
  let : MeasurableSpace Ω := mΩ
  have hm : Measurable (fun a ↦ F (a,a)) :=
    hF.comp ((measurable_id'' h₁).prodMk (measurable_id'' h₂))
  have hM := measurable_rightMean P h₂ F hF
  have hMa := hM.mono h₁ le_rfl
  have hfin' : (∫⁻ a, ∫⁻ b, F (a,b) ∂P ∂P) ≠ ⊤ := by
    rwa [lintegral_rightMean P h₁ h₂ hi F hF]
  have hI := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hIM := integrable_toReal_of_lintegral_ne_top hMa.aemeasurable hfin'
  apply (ae_eq_condExp_of_forall_setIntegral_eq h₁ hI
    (fun _ _ _ ↦ hIM.integrableOn) _ hM.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable).symm
  intro S hS _
  rw [integral_toReal hMa.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hMa hfin')),
    integral_toReal hm.aemeasurable.restrict (ae_restrict_of_ae (ae_lt_top hm hfin)),
    setLIntegral_rightMean P h₁ h₂ hi F hF S hS]

end BCCK.IndependentSigmaConditional
