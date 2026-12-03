module

public import BCCK.CompletedStrongMarkovLimit
public import BCCK.HeatStrongFeller
public import BCCK.HeatTransitionExpectation

/-! # Actual heat-density strong Markov tests on completed bounded stopping pasts

Original transition densities derive both row mass and the actual bounded
observable average. Original positive-time heat continuity supplies the needed
Feller continuity, so no completed-time SMP or transition-regularity conclusion
is inserted as an extra premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedHeatStrongMarkov
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (hn : ∀ u > 0, ∀ y z, 0 ≤ p u y z)
  (hlaw : ∀ u : ℝ≥0, 0 < u → ∀ y, ∀ A : Set X, MeasurableSet A →
    (P y).real (B u ⁻¹' A) = ∫ z in A, p u y z ∂μ)

include hB hp hn hlaw in
/-- The original bounded-observable average is continuous from its actual heat density. -/
theorem continuous_average (u : ℝ≥0) (hu : 0 < u) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    Continuous (fun y ↦ ∫ η, f (B u η) ∂P y) := by
  have hm : ∀ t > 0, ∀ y, ∫ z, p t y z ∂μ = 1 := by
    intro t ht y
    exact HeatTransitionExpectation.row_mass μ (P y) (B ⟨t, ht.le⟩) (p t) y
      (hlaw ⟨t, ht.le⟩ ht y)
  have hK : Continuous (fun q : X × X ↦ p u q.1 q.2) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (show 0 < (u : ℝ) from hu)] using
      PositiveTimeHeat.continuous_slice p hp u hu
  have he : (fun y ↦ ∫ η, f (B u η) ∂P y) = (fun y ↦ ∫ z, p u y z * f z ∂μ) := by
    funext y
    exact HeatTransitionExpectation.expectation μ (P y) (B u) (hB u) (p u) hK.measurable
      (hn u hu) y (hlaw u hu y) f hf
  rw [he]
  exact (HeatStrongFeller.positive_time μ p hp hn hm u hu f hf C hC).1

include hB hp hn hlaw in
/-- Literal original heat/SMP data prove the completed bounded stopping-event identity.
There is NO supplied completed-time SMP, row mass, or Feller-regularity premise. -/
theorem setIntegral (ℱ : Filtration ℝ≥0 mΩ)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (u : ℝ≥0) (hu : 0 < u)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (A : Set (NullMeasurableSpace Ω (P x))) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ ω in A, f (B (τ (PAM.ProbabilityCompletion.forget (P x) ω) + u)
      (PAM.ProbabilityCompletion.forget (P x) ω)) ∂(P x).completion) =
    ∫ ω in A, (∫ η, f (B u η) ∂P (B (τ (PAM.ProbabilityCompletion.forget (P x) ω))
      (PAM.ProbabilityCompletion.forget (P x) ω))) ∂(P x).completion :=
  (CompletedStrongMarkovLimit.integrable_and_setIntegral P ℱ B hsmp x hc τ hτ T hT u hu f hf C hC hb
    (continuous_average μ p P B hB hp hn hlaw u hu f hf.measurable C hb) A hA).2.2

end BCCK.CompletedHeatStrongMarkov
