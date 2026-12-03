module
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Tonelli on two independent original sigma algebras -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.IndependentSigmaTonelli

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
  {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m) (hI : Indep m₁ m₂ P)
local notation "d" => fun ω : Ω ↦ (ω,ω)

include h₁ h₂ in
private theorem measurable_diag : @Measurable Ω (Ω × Ω) m (m₁.prod m₂) d :=
  (measurable_id'' h₁).prodMk (measurable_id'' h₂)

include hI in
/-- The original diagonal has the independent trimmed product law. -/
theorem map_diag : @Measure.map Ω (Ω × Ω) m (m₁.prod m₂) d P =
    @Measure.prod Ω Ω m₁ m₂ (P.trim h₁) (P.trim h₂) := by
  apply Eq.symm
  refine @Measure.prod_eq Ω Ω m₁ m₂ (P.trim h₁) _ (P.trim h₂) _ _ ?_
  intro s t hs ht
  have hst := @MeasurableSet.prod Ω Ω m₁ m₂ s t hs ht
  calc
    _ = P (s ∩ t) := @Measure.map_apply Ω (Ω × Ω) m (m₁.prod m₂) P d
      (@measurable_diag Ω m m₁ m₂ h₁ h₂) _ hst
    _ = P s * P t := (@Indep.indepSet_of_measurableSet Ω m₁ m₂ m P hI s t hs ht).measure_inter_eq_mul
    _ = _ := congrArg₂ (· * ·) (@trim_measurableSet_eq Ω m₁ m P s h₁ hs).symm
      (@trim_measurableSet_eq Ω m₂ m P t h₂ ht).symm

include hI in
/-- An extended nonnegative function on the two independent sigma algebras integrates by Tonelli. -/
theorem lintegral_diag (F : Ω × Ω → ℝ≥0∞)
    (hF : @Measurable (Ω × Ω) ℝ≥0∞ (m₁.prod m₂) _ F) :
    (∫⁻ ω, F (ω,ω) ∂P) =
      @lintegral Ω m₁ (P.trim h₁) (fun a ↦ @lintegral Ω m₂ (P.trim h₂) (fun b ↦ F (a,b))) := by
  have hmap := @lintegral_map Ω (Ω × Ω) m (m₁.prod m₂) P F d hF (@measurable_diag Ω m m₁ m₂ h₁ h₂)
  have hp := @lintegral_prod Ω Ω m₁ m₂ (P.trim h₁) (P.trim h₂) _ F
    (@Measurable.aemeasurable _ _ (m₁.prod m₂) _ F _ hF)
  exact hmap.symm.trans ((congrArg (fun M ↦ @lintegral (Ω × Ω) (m₁.prod m₂) M F)
    (@map_diag Ω m P _ m₁ m₂ h₁ h₂ hI)).trans hp)
end BCCK.IndependentSigmaTonelli
