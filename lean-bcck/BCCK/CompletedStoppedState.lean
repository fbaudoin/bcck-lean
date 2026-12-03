module

public import BCCK.CompletedBallExitTime
public import Mathlib.Probability.Process.Stopping

/-! # Actual stopped states in the completed original stopping past

The original process need only have a.e. continuous paths. An adapted continuous
version is used for the proof; actual original stopped states retain their
values on one full-measure event, and the completed stopped past contains every
original null set. No all-path continuity assumption is imposed on original B.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedStoppedState
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
  (ℱ : Filtration ℝ≥0 mΩ)
local notation "Ωc" => @NullMeasurableSpace Ω mΩ P
local notation "forget" => PAM.ProbabilityCompletion.forget P

/-- Every actual null set belongs to the completed stopping past, not just deterministic pasts. -/
theorem measurableSet_of_null (τ : Ωc → WithTop ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ) τ)
    (A : Set Ωc) (hA : P.completion A = 0) : MeasurableSet[hτ.measurableSpace] A := by
  refine ⟨?_, fun t ↦ ?_⟩
  · exact le_iSup (CompletedBallExitTime.filtration P ℱ) 0 _
      (Filtration.IsComplete.measurableSet_of_null (μ := P.completion) hA 0)
  · exact (Filtration.IsComplete.measurableSet_of_null (μ := P.completion) hA t).inter (hτ t)

/-- The actual completed stopping past already contains its own original-law null augmentation. -/
theorem augment_le (τ : Ωc → WithTop ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ) τ) :
    PAM.IndependenceCompletion.augment hτ.measurableSpace P.completion ≤ hτ.measurableSpace :=
  PAM.IndependenceCompletion.augment_le_of_contains_null le_rfl
    (measurableSet_of_null P ℱ τ hτ)

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)

include hadapt in
/-- The ACTUAL original state at a completed finite stopping time is measurable in its true past. -/
theorem measurable_state (z : X)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : Ωc ↦ (τ (forget ω) : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (fun ω : Ωc ↦ B (τ (forget ω)) (forget ω)) := by
  let V : ℝ≥0 → Ωc → X := fun t ω ↦ CompletedBallExitTime.version B z t (forget ω)
  have ha : StronglyAdapted (CompletedBallExitTime.filtration P ℱ) V := by
    intro t
    exact (CompletedBallExitTime.adapted_version P B ℱ hadapt z hc t).stronglyMeasurable
  have hv := measurable_stoppedValue
    (ha.isStronglyProgressive_of_continuous
      (fun ω ↦ CompletedBallExitTime.continuous_version B z (forget ω))) hτ
  have hv' : Measurable[hτ.measurableSpace]
      (fun ω : Ωc ↦ CompletedBallExitTime.version B z (τ (forget ω)) (forget ω)) := by
    change Measurable[hτ.measurableSpace]
      (fun ω : Ωc ↦ V ((τ (forget ω) : WithTop ℝ≥0).untopA) ω) at hv
    simpa only [V, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] using hv
  have he : (fun ω : Ωc ↦ B (τ (forget ω)) (forget ω)) =ᵐ[P.completion]
      (fun ω : Ωc ↦ CompletedBallExitTime.version B z (τ (forget ω)) (forget ω)) := by
    have hc' : ∀ᵐ ω : Ωc ∂P.completion, Continuous (fun t : ℝ≥0 ↦ B t (forget ω)) := by
      change ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)
      exact hc
    filter_upwards [hc'] with ω hω
    exact (ite_eq_left hω).symm
  intro A hA
  apply augment_le P ℱ _ hτ
  refine ⟨_, hv' hA, ?_⟩
  exact he.fun_comp (fun y ↦ y ∈ A)

end BCCK.CompletedStoppedState
