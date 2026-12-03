module

public import BCCK.CompletedStoppingPast
public import BCCK.StrongMarkovStateProperty
public import PAM.CompletionConditionalExpectation

/-! # Original strong Markov tests against genuinely completed earlier pasts

The strong Markov statement is used only at a genuine ORIGINAL finite-range
stopping time. Finite-level representatives then transport its actual integral
identity to completed earlier stopping events. No completed-time SMP is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedStrongMarkovTest
variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

/-- Actual original integrable test identities extend to earlier completed stopped events. -/
theorem setIntegral_transport (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (hfσ : (Set.range σ).Finite) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : NullMeasurableSpace Ω P ↦
        (τ (PAM.ProbabilityCompletion.forget P ω) : WithTop ℝ≥0)))
    (hle : ∀ᵐ ω ∂P, τ ω ≤ σ ω) (f g : Ω → ℝ) (hf : Integrable f P)
    (hg : Integrable g P)
    (he : ∀ A : Set Ω, MeasurableSet[hσ.measurableSpace] A →
      (∫ ω in A, f ω ∂P) = ∫ ω in A, g ω ∂P)
    (A : Set (NullMeasurableSpace Ω P)) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ ω in A, f (PAM.ProbabilityCompletion.forget P ω) ∂P.completion) =
      ∫ ω in A, g (PAM.ProbabilityCompletion.forget P ω) ∂P.completion := by
  obtain ⟨D, hD, hAD⟩ :=
    CompletedStoppingPast.earlier_past_le_augment P ℱ σ hσ τ hτ hle hfσ A hA
  have hDm : MeasurableSet D := hσ.measurableSpace_le D hD
  have hADc : A =ᵐ[P.completion] (D : Set Ω) := hAD
  calc
    _ = ∫ ω in D, f (PAM.ProbabilityCompletion.forget P ω) ∂P.completion :=
      setIntegral_congr_set hADc
    _ = ∫ ω in D, f ω ∂P :=
      PAM.CompletionConditionalExpectation.setIntegral_eq f hf.aestronglyMeasurable D hDm
    _ = ∫ ω in D, g ω ∂P := he D hD
    _ = ∫ ω in D, g (PAM.ProbabilityCompletion.forget P ω) ∂P.completion :=
      (PAM.CompletionConditionalExpectation.setIntegral_eq g hg.aestronglyMeasurable D hDm).symm
    _ = _ := setIntegral_congr_set hADc.symm

/-- Original state SMP at a raw finite-range time gives the completed earlier test identity. -/
theorem original_smp (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (hfσ : (Set.range σ).Finite) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (hle : ∀ᵐ ω ∂P x, τ ω ≤ σ ω) (u : ℝ≥0) (hu : 0 < u)
    (f : X → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C)
    (A : Set (NullMeasurableSpace Ω (P x))) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ ω in A, f (B (σ (PAM.ProbabilityCompletion.forget (P x) ω) + u)
      (PAM.ProbabilityCompletion.forget (P x) ω)) ∂(P x).completion) =
    ∫ ω in A, (∫ η, f (B u η) ∂P (B (σ (PAM.ProbabilityCompletion.forget (P x) ω))
      (PAM.ProbabilityCompletion.forget (P x) ω))) ∂(P x).completion := by
  obtain ⟨hi, he⟩ := hsmp x σ hσ u hu f hf hb
  have hg : Integrable (fun ω ↦ ∫ η, f (B u η) ∂P (B (σ ω) ω)) (P x) :=
    integrable_condExp.congr he
  refine setIntegral_transport (P x) ℱ σ hσ hfσ τ hτ hle _ _ hi hg ?_ A hA
  intro D hD
  calc
    _ = ∫ ω in D, (P x)[(fun ω ↦ f (B (σ ω + u) ω)) | hσ.measurableSpace] ω ∂P x :=
      (setIntegral_condExp hσ.measurableSpace_le hi hD).symm
    _ = _ := integral_congr_ae (ae_restrict_of_ae he)

end BCCK.CompletedStrongMarkovTest
