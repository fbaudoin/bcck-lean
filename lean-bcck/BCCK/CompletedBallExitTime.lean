module

public import BCCK.ContinuousBallExitTime
public import PAM.IndependenceCompletion
public import PAM.ProbabilityCompletion
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Original a.e.-continuous ball exits in the true completed original filtration

The same points, paths and outer measure are retained. The original ambient
space is first genuinely completed; each original past is then augmented by
all ambient null sets. A continuous auxiliary version proves that the ORIGINAL
exit time is stopping there. Original completeness is never assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedBallExitTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
local notation "Ωc" => @NullMeasurableSpace Ω mΩ P
local notation "forget" => PAM.ProbabilityCompletion.forget P

/-- Original pasts plus all original ambient null sets, inside the genuine ambient completion. -/
def filtration (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := PAM.IndependenceCompletion.augment (ℱ t) P
  mono' _ _ h := PAM.IndependenceCompletion.augment_mono (ℱ.mono h)
  le' t := PAM.IndependenceCompletion.augment_mono (ℱ.le t)

/-- Every completed time slice contains every actual original null set and all its subsets. -/
instance filtration_isComplete (ℱ : Filtration ℝ≥0 mΩ) : (filtration P ℱ).IsComplete P.completion where
  measurableSet_of_null _ hs t :=
    PAM.IndependenceCompletion.measurableSet_augment_of_null (ℱ t) hs

/-- The completed law is literally the original outer measure on every original set of samples. -/
theorem completion_apply (A : Set Ω) : P.completion A = P A := rfl

/-- Completion retains precisely the original a.e. assertions, without an original completeness premise. -/
theorem completion_ae : ae P.completion = ae P := rfl

variable {X : Type*} [MetricSpace X] (B : ℝ≥0 → Ω → X)

/-- The single full-probability path-regularity event used only for the proof. -/
def good : Set Ω := {ω | Continuous (fun t : ℝ≥0 ↦ B t ω)}

/-- Auxiliary all-path continuous version on the same samples; the final stopping time uses original B. -/
def version (z : X) (t : ℝ≥0) (ω : Ω) : X := if ω ∈ good B then B t ω else z

/-- Every path of the auxiliary version is actually continuous. -/
theorem continuous_version (z : X) (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ version B z t ω) := by
  by_cases hω : ω ∈ good B
  · have hc : Continuous (fun t : ℝ≥0 ↦ B t ω) := hω
    simpa only [version, ite_eq_left hω] using hc
  · simpa only [version, ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 ↦ z))

/-- A single original full-measure event gives agreement at ALL original times simultaneously. -/
theorem version_ae (z : X) (hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, version B z t ω = B t ω := by
  filter_upwards [hc] with ω hω
  intro t
  exact ite_eq_left hω

variable [MeasurableSpace X] [BorelSpace X] (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)

include hadapt in
omit [MetricSpace X] [BorelSpace X] in
/-- The ORIGINAL process remains adapted to its actual completed original pasts. -/
theorem adapted_original : Adapted (filtration P ℱ) (fun t (ω : Ωc) ↦ B t (forget ω)) := by
  intro t
  change Measurable[PAM.IndependenceCompletion.augment (ℱ t) P] (B t)
  exact (hadapt t).mono (PAM.IndependenceCompletion.le_augment (ℱ t)) le_rfl

omit [MeasurableSpace X] [BorelSpace X] in
/-- Source a.e. continuity makes the good-path event measurable at every completed time. -/
theorem measurableSet_good (hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) (t : ℝ≥0) :
    MeasurableSet[filtration P ℱ t] {ω : Ωc | forget ω ∈ good B} := by
  have hnull : P.completion {ω : Ωc | forget ω ∉ good B} = 0 := by
    change P {ω | ¬Continuous (fun t : ℝ≥0 ↦ B t ω)} = 0
    exact ae_iff.mp hc
  have hm := Filtration.IsComplete.measurableSet_of_null (𝓕 := filtration P ℱ)
    (μ := P.completion) hnull t
  simpa only [compl_ofPred, not_not] using hm.compl

include hadapt in
omit [BorelSpace X] in
/-- The proof's continuous version is adapted to the SAME completed original filtration. -/
theorem adapted_version (z : X) (hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    Adapted (filtration P ℱ) (fun t (ω : Ωc) ↦ version B z t (forget ω)) := by
  intro t
  exact (adapted_original P B ℱ hadapt t).piecewise (measurableSet_good P B ℱ hc t) measurable_const

include hadapt in
/-- The ACTUAL original first exit is stopping in its true completed original filtration. -/
theorem isStoppingTime (z x : X) (R : ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    IsStoppingTime (filtration P ℱ) (fun ω : Ωc ↦
      ContinuousBallExitTime.firstHit B x R (forget ω)) := by
  have hmod := ContinuousBallExitTime.isStoppingTime
    (fun t (ω : Ωc) ↦ version B z t (forget ω)) (filtration P ℱ)
    (adapted_version P B ℱ hadapt z hc) (fun ω ↦ continuous_version B z (forget ω)) x R
  intro T
  have he : {ω : Ωc | ContinuousBallExitTime.firstHit B x R (forget ω) ≤ T} =ᵐ[P.completion]
      {ω : Ωc | ContinuousBallExitTime.firstHit
        (fun t (η : Ωc) ↦ version B z t (forget η)) x R ω ≤ T} := by
    have hc' : ∀ᵐ ω : Ωc ∂P.completion, Continuous (fun t : ℝ≥0 ↦ B t (forget ω)) := by
      change ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)
      exact hc
    filter_upwards [hc'] with ω hω
    have hh : ContinuousBallExitTime.firstHit
        (fun t (η : Ωc) ↦ version B z t (forget η)) x R ω =
        ContinuousBallExitTime.firstHit B x R (forget ω) := by
      have hg : forget ω ∈ good B := hω
      have hsets : ContinuousBallExitTime.hitSet
          (fun t (η : Ωc) ↦ version B z t (forget η)) x R ω =
          ContinuousBallExitTime.hitSet B x R (forget ω) := by
        ext t
        simp only [ContinuousBallExitTime.hitSet, mem_ofPred_eq, version, ite_eq_left hg]
      simp only [ContinuousBallExitTime.firstHit, hsets]
    change (ContinuousBallExitTime.firstHit B x R (forget ω) ≤ T) =
      (ContinuousBallExitTime.firstHit
        (fun t (η : Ωc) ↦ version B z t (forget η)) x R ω ≤ T)
    rw [hh]
  exact Filtration.IsComplete.measurableSet_of_ae_eq (hmod T) he

include hadapt in
/-- The ACTUAL original bounded exit is a finite stopping time of those completed original pasts. -/
theorem isStoppingTime_bounded (z x : X) (R : ℝ) (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B t ω)) :
    IsStoppingTime (filtration P ℱ) (fun ω : Ωc ↦
      (ContinuousBallExitTime.bounded B x R T (forget ω) : WithTop ℝ≥0)) := by
  have hs := (isStoppingTime P B ℱ hadapt z x R hc).min_const T
  simpa only [ContinuousBallExitTime.coe_bounded] using hs

end BCCK.CompletedBallExitTime
