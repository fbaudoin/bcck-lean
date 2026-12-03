module
public import BCCK.IndependentSigmaConditional
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Ordinary conditional Fubini for the genuine integrable product of independent time windows. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.SignedRestartConditional

variable {X Ω : Type*} [mX : MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hi : Indep m₁ m₂ P)
  (f g : X × Ω → ℝ)
  (hf : @Measurable _ _ ((mX).prod m₁) _ f) (hg : @Measurable _ _ ((mX).prod m₂) _ g)

local notation "A" => fun z ↦ ∫ ω, ‖f (z,ω)‖ ∂P
local notation "B" => fun z ↦ ∫ ω, ‖g (z,ω)‖ ∂P

omit [SigmaFinite μ] in
theorem integral_norm_le (u : Ω → ℝ) (hu : MemLp u 2 P) : (∫ ω, ‖u ω‖ ∂P) ≤ lpNorm u 2 P := by
  rw [← lpNorm_one_eq_integral_norm hu.aestronglyMeasurable]
  exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

include h₁ h₂ hi hf hg in
/-- Condition the original spatial product without any positivity assumption on either field. -/
theorem conditional (q : X → ℝ) (hq : Measurable q)
    (hf₂ : ∀ z, MemLp (fun ω ↦ f (z,ω)) 2 P)
    (hg₂ : ∀ z, MemLp (fun ω ↦ g (z,ω)) 2 P)
    (hm : ∀ z, (∫ ω, g (z,ω) ∂P) = q z)
    (D : X → ℝ) (hD : Integrable D μ)
    (hb : ∀ z, lpNorm (fun ω ↦ f (z,ω)) 2 P * lpNorm (fun ω ↦ g (z,ω)) 2 P ≤ D z) :
    let F := fun ω ↦ ∫ z, f (z,ω) * g (z,ω) ∂μ
    let E := fun ω ↦ ∫ z, f (z,ω) * q z ∂μ
    (∀ᵐ ω ∂P, Integrable (fun z ↦ f (z,ω) * q z) μ) ∧
      Integrable F P ∧ Integrable E P ∧ (P[F | m₁] =ᵐ[P] E) := by
  let : MeasurableSpace Ω := mΩ
  have hfa : Measurable f := hf.mono (MeasurableSpace.prod_mono le_rfl h₁) le_rfl
  have hga : Measurable g := hg.mono (MeasurableSpace.prod_mono le_rfl h₂) le_rfl
  let M : X × Ω → ℝ := fun w ↦ f w*g w
  let N : X × Ω → ℝ := fun w ↦ f w*q w.1
  have hM : Measurable M := hfa.mul hga
  have hN : Measurable N := hfa.mul (hq.comp measurable_fst)
  have hμf (z : X) : @Measurable Ω _ m₁ _ (fun ω ↦ f (z,ω)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hμg (z : X) : @Measurable Ω _ m₂ _ (fun ω ↦ g (z,ω)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hab (z : X) : A z * B z ≤ D z :=
    (mul_le_mul (integral_norm_le P _ (hf₂ z)) (integral_norm_le P _ (hg₂ z))
      (integral_nonneg (fun _ ↦ norm_nonneg _)) lpNorm_nonneg).trans (hb z)
  have hiM : Integrable M (μ.prod P) := by
    apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun z ↦ (hf₂ z).integrable_mul (hg₂ z)),?_⟩
    apply hD.mono' hM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      have hI : IndepFun (fun ω ↦ ‖f (z,ω)‖) (fun ω ↦ ‖g (z,ω)‖) P :=
        indep_of_indep_of_le hi (by
          let : MeasurableSpace Ω := m₁
          exact (hμf z).norm.comap_le) (by
          let : MeasurableSpace Ω := m₂
          exact (hμg z).norm.comap_le)
      change (∫ ω, ‖f (z,ω)*g (z,ω)‖ ∂P) ≤ _
      rw [show (fun ω ↦ ‖f (z,ω)*g (z,ω)‖) = fun ω ↦ ‖f (z,ω)‖*‖g (z,ω)‖ from
        funext fun ω ↦ norm_mul _ _,
        hI.integral_fun_mul_eq_mul_integral (hf₂ z).aestronglyMeasurable.norm (hg₂ z).aestronglyMeasurable.norm]
      exact hab z
  have hiN : Integrable N (μ.prod P) := by
    apply (integrable_prod_iff hN.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun z ↦ ((hf₂ z).integrable (by norm_num)).mul_const (q z)),?_⟩
    apply hD.mono' hN.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      change (∫ ω, ‖f (z,ω)*q z‖ ∂P) ≤ _
      simp only [norm_mul, integral_mul_const]
      have hqB : ‖q z‖ ≤ B z := by rw [← hm]; exact norm_integral_le_integral_norm _
      exact (mul_le_mul_of_nonneg_left hqB (integral_nonneg (fun _ ↦ norm_nonneg _))).trans (hab z)
  have hIntM := hiM.swap.integral_prod_left (f := fun ωz : Ω × X ↦ M (ωz.2,ωz.1))
  have hIntN := hiN.swap.integral_prod_left (f := fun ωz : Ω × X ↦ N (ωz.2,ωz.1))
  have hSa := ((integrable_prod_iff (hN.comp measurable_swap).aestronglyMeasurable).mp hiN.swap).1
  refine ⟨hSa,hIntM,hIntN,?_⟩
  have hEm : @Measurable Ω ℝ m₁ _ (fun ω ↦ ∫ z, N (z,ω) ∂μ) := by
    let : MeasurableSpace Ω := m₁
    exact (((hf.comp measurable_swap).mul (hq.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  apply (ae_eq_condExp_of_forall_setIntegral_eq h₁ hIntM
    (fun _ _ _ ↦ hIntN.integrableOn) _ hEm.stronglyMeasurable.aestronglyMeasurable).symm
  intro S hS _
  have hMS : Integrable M (μ.prod (P.restrict S)) :=
    hiM.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hNS : Integrable N (μ.prod (P.restrict S)) :=
    hiN.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  change (∫ ω in S, ∫ z, N (z,ω) ∂μ ∂P) = ∫ ω in S, ∫ z, M (z,ω) ∂μ ∂P
  rw [← integral_prod_symm _ hNS, ← integral_prod_symm _ hMS, integral_prod _ hNS, integral_prod _ hMS]
  apply integral_congr_ae
  exact Eventually.of_forall fun z ↦ by
    change (∫ ω in S, f (z,ω)*q z ∂P) = ∫ ω in S, f (z,ω)*g (z,ω) ∂P
    rw [integral_mul_const, ← hm, ← integral_indicator (h₁ S hS), ← integral_indicator (h₁ S hS)]
    have hfi : @Measurable Ω _ m₁ _ (S.indicator (fun ω ↦ f (z,ω))) := (hμf z).indicator hS
    have hi' : IndepFun (S.indicator (fun ω ↦ f (z,ω))) (fun ω ↦ g (z,ω)) P :=
      indep_of_indep_of_le hi hfi.comap_le (hμg z).comap_le
    rw [← hi'.integral_fun_mul_eq_mul_integral (hfi.mono h₁ le_rfl).aestronglyMeasurable
      (hg₂ z).aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ S <;> simp [hω]

end BCCK.SignedRestartConditional
