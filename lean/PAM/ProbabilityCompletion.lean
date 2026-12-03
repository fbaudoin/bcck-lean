module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Actual transport from an arbitrary measure to its ambient completion

The underlying points and outer measure are unchanged. The forgetful map is
measure preserving. Original measurable observables retain their integrals and
integrability. No descent of an arbitrary completion-only observable is assumed.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace PAM.ProbabilityCompletion
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Identity on points, from the completed sigma algebra to the original one. -/
def forget : NullMeasurableSpace Ω μ → Ω := fun ω ↦ ω

theorem measurable_forget : Measurable (forget μ) :=
  measurable_id.nullMeasurable.measurable'

/-- The actual original measure is the pushforward of its completion. -/
theorem measurePreserving_forget : MeasurePreserving (forget μ) μ.completion μ := by
  refine ⟨measurable_forget μ, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_forget μ) hs]
  rfl

instance probability_completion [IsProbabilityMeasure μ] : IsProbabilityMeasure μ.completion :=
  ⟨by change μ Set.univ = 1; exact measure_univ⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual original Bochner integrals are unchanged, with genuine measurability. -/
theorem integral_eq {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    (∫ ω, f (forget μ ω) ∂μ.completion) = ∫ ω, f ω ∂μ := by
  have hm : AEStronglyMeasurable f (μ.completion.map (forget μ)) := by
    rw [(measurePreserving_forget μ).map_eq]
    exact hf
  simpa only [(measurePreserving_forget μ).map_eq] using
    (integral_map (measurable_forget μ).aemeasurable hm).symm

omit [NormedSpace ℝ E] in
/-- Integrability is transported in both directions for an original observable. -/
theorem integrable_iff {f : Ω → E} (hf : AEStronglyMeasurable f μ) :
    Integrable (fun ω ↦ f (forget μ ω)) μ.completion ↔ Integrable f μ :=
  (measurePreserving_forget μ).integrable_comp hf

end PAM.ProbabilityCompletion
