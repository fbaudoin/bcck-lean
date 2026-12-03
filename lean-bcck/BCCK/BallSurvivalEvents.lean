module

public import BCCK.BallKilledLaw
public import BCCK.BallSurvivalIntegralLimit

/-! # Actual completed original survival/return past events and concatenation

Events are built from the SAME first exit and original endpoint. Their true
completed-past measurability and continuous-time concatenation are proved; no
discrete hitting theorem, terminal-boundary nullity or future-path law is used.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalEvents
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- True survival to T and original endpoint in the open core, under the actual law completion. -/
def event (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ) (T : ℝ≥0) :
    Set (NullMeasurableSpace Ω Q) :=
  BallKilledLaw.survives Q B z R T ∩
    {ω | dist (B T (PAM.ProbabilityCompletion.forget Q ω)) z < ρ}

/-- This ACTUAL survival/return event is measurable in the original completed time-T past. -/
theorem measurable_past (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B) (z : X) (R ρ : ℝ) (T : ℝ≥0)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω)) :
    MeasurableSet[CompletedBallExitTime.filtration Q ℱ T] (event Q B z R ρ T) := by
  have hs := CompletedBallExitTime.isStoppingTime Q B ℱ hadapt z z R hc
  have hstate : Measurable[CompletedBallExitTime.filtration Q ℱ T]
      (fun ω : NullMeasurableSpace Ω Q ↦ B T (PAM.ProbabilityCompletion.forget Q ω)) := by
    change Measurable[PAM.IndependenceCompletion.augment (ℱ T) Q] (B T)
    exact (hadapt T).mono (PAM.IndependenceCompletion.le_augment (ℱ T)) le_rfl
  exact (hs.measurableSet_gt T).inter (hstate Metric.isOpen_ball.measurableSet)

omit [MeasurableSpace X] [BorelSpace X] mΩ in
/-- ACTUAL strict survival concatenates on adjacent continuous-time intervals. -/
theorem concatenate (B : ℝ≥0 → Ω → X) (ω : Ω)
    (hc : Continuous (fun u ↦ B u ω)) (z : X) (R ρ : ℝ) (T h : ℝ≥0)
    (hpast : (T : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω)
    (hfuture : BallSurvivalIntegralLimit.target B z R ρ h T ω = 1) :
    (T + h : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ∧
      dist (B (T + h) ω) z < ρ := by
  have hp := (BallSurvivalPathLimit.survives_iff B ω hc z R T).mp hpast
  unfold BallSurvivalIntegralLimit.target at hfuture
  split_ifs at hfuture with hf
  · refine ⟨?_, hf.2⟩
    apply (BallSurvivalPathLimit.survives_iff B ω hc z R (T + h)).mpr
    intro u hu
    by_cases huT : u ≤ T
    · exact hp u huT
    · have hTu : T ≤ u := (lt_of_not_ge huT).le
      have hdiff : u - T ≤ h := (tsub_le_iff_right).mpr (by simpa only [add_comm] using hu)
      simpa only [add_tsub_cancel_of_le hTu] using hf.1 (u - T) hdiff
  · norm_num at hfuture

omit [MeasurableSpace X] [BorelSpace X] in
/-- Initial core occupancy gives a.e. initial survival/return, without all-path continuity. -/
theorem zero_event_ae (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ)
    (hρR : ρ ≤ R) (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
    (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < ρ) :
    ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion, ω ∈ event Q B z R ρ 0 := by
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun u ↦ B u (PAM.ProbabilityCompletion.forget Q ω)) ∧
      dist (B 0 (PAM.ProbabilityCompletion.forget Q ω)) z < ρ := by
    change ∀ᵐ ω ∂Q, Continuous (fun u ↦ B u ω) ∧ dist (B 0 ω) z < ρ
    exact hc.and hstart
  filter_upwards [hgood] with ω hω
  exact ⟨ContinuousBallExitTime.firstHit_pos B z R _ hω.1 (hω.2.trans_le hρR), hω.2⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- The true initial survival/return event has ORIGINAL probability one. -/
theorem zero_real_mass (Q : Measure Ω) [IsProbabilityMeasure Q]
    (B : ℝ≥0 → Ω → X) (z : X) (R ρ : ℝ) (hρR : ρ ≤ R)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
    (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < ρ) :
    Q.completion.real (event Q B z R ρ 0) = 1 := by
  have he : event Q B z R ρ 0 =ᵐ[Q.completion] univ :=
    (zero_event_ae Q B z R ρ hρR hc hstart).mono (fun _ hω ↦ propext (iff_of_true hω trivial))
  rw [measureReal_congr he, probReal_univ]

end BCCK.BallSurvivalEvents
