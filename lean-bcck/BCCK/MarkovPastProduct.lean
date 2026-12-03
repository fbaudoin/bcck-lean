module

public import BCCK.StrongMarkovStateProperty
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Actual state Markov transport against bounded past products

The original state SMP at a deterministic time is tested against ANY bounded
past-measurable scalar weight. In particular finite products of observations
and past-event indicators can be eliminated one future observation at a time.
This is an actual conditional-expectation consequence, not a supplied path SMP.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
noncomputable section
namespace BCCK.MarkovPastProduct
variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)

include hsmp in
omit [∀ x, IsProbabilityMeasure (P x)] in
/-- The genuine original state SMP gives the actual deterministic-time conditional formula. -/
theorem conditional (x : X) (T s : ℝ≥0) (hs : 0 < s) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C) :
    Integrable (fun ω ↦ f (B (T + s) ω)) (P x) ∧
      (P x)[(fun ω ↦ f (B (T + s) ω)) | ℱ T] =ᵐ[P x]
        (fun ω ↦ ∫ η, f (B s η) ∂P (B T ω)) := by
  have hh := hsmp x (fun _ ↦ T) (isStoppingTime_const ℱ T) s hs f hf ⟨C, hC, hb⟩
  simpa only [IsStoppingTime.measurableSpace_const] using hh

include hsmp in
/-- Every actual bounded original-past weight transports the future observation through SMP. -/
theorem integral_product (x : X) (T s : ℝ≥0) (hs : 0 < s) (f : X → ℝ)
    (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (w : Ω → ℝ) (hw : Measurable[ℱ T] w) (D : ℝ) (hbw : ∀ ω, ‖w ω‖ ≤ D) :
    Integrable (fun ω ↦ w ω * f (B (T + s) ω)) (P x) ∧
      Integrable (fun ω ↦ w ω * ∫ η, f (B s η) ∂P (B T ω)) (P x) ∧
      (∫ ω, w ω * f (B (T + s) ω) ∂P x) =
        ∫ ω, w ω * (∫ η, f (B s η) ∂P (B T ω)) ∂P x := by
  obtain ⟨hi, he⟩ := conditional P ℱ B hsmp x T s hs f hf C hC hb
  have hmul : Integrable (fun ω ↦ w ω * f (B (T + s) ω)) (P x) :=
    hi.bdd_mul (hw.mono (ℱ.le T) le_rfl).aestronglyMeasurable
      (Eventually.of_forall hbw)
  have hpull := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hmul hi
  have hprod : (P x)[(fun ω ↦ w ω * f (B (T + s) ω)) | ℱ T] =ᵐ[P x]
      (fun ω ↦ w ω * ∫ η, f (B s η) ∂P (B T ω)) :=
    hpull.trans (he.mono (fun ω hω ↦ congrArg (fun a ↦ w ω * a) hω))
  refine ⟨hmul, integrable_condExp.congr hprod, ?_⟩
  calc
    _ = ∫ ω, (P x)[(fun ω ↦ w ω * f (B (T + s) ω)) | ℱ T] ω ∂P x :=
      (integral_condExp (ℱ.le T)).symm
    _ = _ := integral_congr_ae hprod

end BCCK.MarkovPastProduct
