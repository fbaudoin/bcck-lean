module

public import PAM.CompletionScalarLp
public import PAM.CompletionPastMeasurability
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Actual conditional projections across ambient completion

Conditional expectations are identified by their original measurable test sets.
Observation sigma algebras may change by null sets, so finite completed Wiener
coordinates can be replaced by genuinely original measurable representatives.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section
namespace PAM.CompletionConditionalExpectation
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
local notation "Ωᶜ" => @NullMeasurableSpace Ω mΩ μ

/-- Original measurable test-set integrals are unchanged by completion. -/
theorem setIntegral_eq (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ)
    (A : Set Ω) (hA : MeasurableSet A) :
    (∫ ω in A, f ω ∂μ.completion) = ∫ ω in A, f ω ∂μ := by
  calc
    _ = ∫ ω : Ωᶜ, A.indicator f ω ∂μ.completion :=
      (integral_indicator (μ := μ.completion) hA.nullMeasurableSet).symm
    _ = ∫ ω : Ω, A.indicator f ω ∂μ := ProbabilityCompletion.integral_eq μ (hf.indicator hA)
    _ = _ := integral_indicator hA

section Finite
variable [IsFiniteMeasure μ]

/-- Conditional expectations agree when their conditioning sigma algebras
agree modulo original null sets; the completed one need not lie in the raw ambient space. -/
theorem condExp_of_augment (m : MeasurableSpace Ω) (n : MeasurableSpace Ωᶜ)
    (hm : m ≤ mΩ)
    (hn : n ≤ @eventuallyMeasurableSpace Ω mΩ (ae μ) inferInstance)
    (hmn : m ≤ IndependenceCompletion.augment n μ)
    (hnm : n ≤ IndependenceCompletion.augment m μ)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (fun ω : Ω ↦ μ.completion[(fun ω : Ωᶜ ↦ f ω) | n] ω) =ᵐ[μ]
      μ[f | m] := by
  let : MeasurableSpace Ω := mΩ
  let hfc : IsFiniteMeasure μ.completion :=
    ⟨by change μ univ < ⊤; exact measure_lt_top _ _⟩
  let hfn : @IsFiniteMeasure Ωᶜ n (μ.completion.trim hn) :=
    @isFiniteMeasure_trim Ωᶜ n _ μ.completion hn hfc
  let hsn : @SigmaFinite Ωᶜ n (μ.completion.trim hn) :=
    @IsFiniteMeasure.toSigmaFinite Ωᶜ n (μ.completion.trim hn) hfn
  let g : Ωᶜ → ℝ := μ.completion[(fun ω ↦ f ω) | n]
  have hgi : Integrable g μ.completion := integrable_condExp
  have hgri : Integrable (fun ω : Ω ↦ g ω) μ :=
    (CompletionScalarLp.integrable_iff μ _ hgi.aestronglyMeasurable).mp hgi
  have hgm : AEStronglyMeasurable[m] (fun ω : Ω ↦ g ω) μ :=
    CompletionPastMeasurability.stronglyMeasurable_augment_aestronglyMeasurable m
      ((show StronglyMeasurable[n] g from stronglyMeasurable_condExp).mono hnm)
  apply ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ ↦ hgri.integrableOn) _ hgm
  intro A hA _
  obtain ⟨B, hB, hAB⟩ := hmn A hA
  have hfC : Integrable (fun ω : Ωᶜ ↦ f ω) μ.completion :=
    (ProbabilityCompletion.integrable_iff μ hf.aestronglyMeasurable).mpr hf
  calc
    (∫ ω in A, g ω ∂μ) = ∫ ω in A, g ω ∂μ.completion :=
      (setIntegral_eq (fun ω : Ω ↦ g ω) hgri.aestronglyMeasurable A (hm _ hA)).symm
    _ = ∫ ω in B, g ω ∂μ.completion := setIntegral_congr_set hAB
    _ = ∫ ω in B, f ω ∂μ.completion :=
      @setIntegral_condExp Ωᶜ ℝ n _ μ.completion (fun ω ↦ f ω) B _ _ _ hn hsn hfC hB
    _ = ∫ ω in A, f ω ∂μ.completion := setIntegral_congr_set hAB.symm
    _ = ∫ ω in A, f ω ∂μ := setIntegral_eq f hf.aestronglyMeasurable A (hm _ hA)

/-- The same original sub-sigma algebra gives exactly the same conditional expectation. -/
theorem condExp_eq (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (f : Ω → ℝ)
    (hf : Integrable f μ) :
    (fun ω : Ω ↦ μ.completion[(fun ω : Ωᶜ ↦ f ω) | m] ω) =ᵐ[μ]
      μ[f | m] := by
  let : MeasurableSpace Ω := mΩ
  exact condExp_of_augment m m hm (hm.trans le_eventuallyMeasurableSpace)
    (IndependenceCompletion.le_augment m) (IndependenceCompletion.le_augment m) f hf

omit [IsFiniteMeasure μ] in
/-- A.e. equal original and completed observation maps generate the same event classes. -/
theorem comap_le_augment {E : Type*} [MeasurableSpace E]
    (c : Ω → E) (C : Ωᶜ → E)
    (he : c =ᵐ[μ] fun ω ↦ C ω) :
    MeasurableSpace.comap c inferInstance ≤ IndependenceCompletion.augment
      (MeasurableSpace.comap C inferInstance) μ := by
  rintro A ⟨B, hB, rfl⟩
  refine ⟨C ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
  filter_upwards [he] with ω hω
  exact congrArg (fun z ↦ z ∈ B) hω

/-- Actual conditional expectations given a completed observation equal their
original conditional expectations given an original a.e. observation version. -/
theorem condExp_observation {E : Type*} [MeasurableSpace E]
    (c : Ω → E) (C : Ωᶜ → E)
    (hc : Measurable c) (hC : Measurable C) (he : c =ᵐ[μ] fun ω ↦ C ω)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    (fun ω : Ω ↦ μ.completion[(fun ω : Ωᶜ ↦ f ω) |
      MeasurableSpace.comap C inferInstance] ω) =ᵐ[μ]
        μ[f | MeasurableSpace.comap c inferInstance] := by
  apply condExp_of_augment _ _ hc.comap_le hC.comap_le
    (comap_le_augment c C he) _ f hf
  rintro A ⟨B, hB, rfl⟩
  refine ⟨c ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
  filter_upwards [he] with ω hω
  exact congrArg (fun z ↦ z ∈ B) hω.symm

end Finite

end PAM.CompletionConditionalExpectation
