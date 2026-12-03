module

public import BCCK.CompletedHeatStrongMarkov
public import BCCK.CompletedStoppedState

/-! # Genuine original SMP at completed bounded stopping times

The conditional expectation is identified by the PROVED completed stopping-test
integrals. Actual stopped-state measurability and both integrabilities are
derived, not supplied. The source adapter derives its Feller input from the
same original heat density and never assumes raw-law completeness.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedStrongMarkovConditional
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
  (hc : ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω))
  (τ : Ω → ℝ≥0)
  (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
    (fun ω : NullMeasurableSpace Ω (P x) ↦
      (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
  (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (u : ℝ≥0) (hu : 0 < u)
  (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
local notation "Ωc" => @NullMeasurableSpace Ω mΩ (P x)
local notation "forget" => PAM.ProbabilityCompletion.forget (P x)

include hadapt hsmp hc hT hu hf hC hb in
/-- The original transition average is the genuine completed stopping-time conditional mean. -/
theorem conditional (hg : Continuous (fun y ↦ ∫ η, f (B u η) ∂P y)) :
    (fun ω : Ωc ↦ ∫ η, f (B u η) ∂P (B (τ (forget ω)) (forget ω))) =ᵐ[(P x).completion]
      (P x).completion[(fun ω : Ωc ↦ f (B (τ (forget ω) + u) (forget ω))) |
        hτ.measurableSpace] := by
  have hm := CompletedStrongMarkovLimit.integrable_and_setIntegral P ℱ B hsmp x hc τ hτ
    T hT u hu f hf C hC hb hg univ MeasurableSet.univ
  have hstate := CompletedStoppedState.measurable_state (P x) ℱ B hadapt x hc τ hτ
  apply ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hm.1
    (fun _ _ _ ↦ hm.2.1.integrableOn)
  · intro A hA _
    exact (CompletedStrongMarkovLimit.integrable_and_setIntegral P ℱ B hsmp x hc τ hτ
      T hT u hu f hf C hC hb hg A hA).2.2.symm
  · exact (hg.measurable.comp hstate).stronglyMeasurable.aestronglyMeasurable

include hadapt hsmp hc hT hu hf hC hb in
/-- Literal original heat/SMP data DERIVE the completed stopping conditional state identity.
No completed-time SMP, row-mass or Feller estimate is an input. -/
theorem source_conditional (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ s > 0, ∀ y z, 0 ≤ p s y z)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ z in A, p s y z ∂μ) :
    (fun ω : Ωc ↦ ∫ η, f (B u η) ∂P (B (τ (forget ω)) (forget ω))) =ᵐ[(P x).completion]
      (P x).completion[(fun ω : Ωc ↦ f (B (τ (forget ω) + u) (forget ω))) |
        hτ.measurableSpace] :=
  conditional P ℱ B hadapt hsmp x hc τ hτ T hT u hu f hf C hC hb
    (CompletedHeatStrongMarkov.continuous_average μ p P B
      (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hp hn hlaw u hu f hf.measurable C hb)

end BCCK.CompletedStrongMarkovConditional
