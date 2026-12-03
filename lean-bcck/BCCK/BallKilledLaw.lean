module

public import BCCK.BallExitHorizon
public import BCCK.CompletedBallExitTime
public import PAM.ProbabilityCompletion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The actual original killed path law

Killing means restricting the SAME original completed starting law to the true
survival event {firstHit>t}, then mapping the unchanged original horizon state.
No candidate heat-kernel difference is merely named the killed law.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallKilledLaw
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- The actual strict survival event under the true original-law completion. -/
def survives (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) :
    Set (NullMeasurableSpace Ω Q) :=
  {ω | (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R
    (PAM.ProbabilityCompletion.forget Q ω)}

/-- Actual original killed law: surviving original paths at the original horizon. -/
def law (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) : Measure X :=
  (Q.completion.restrict (survives Q B z R t)).map
    (fun ω ↦ B t (PAM.ProbabilityCompletion.forget Q ω))

variable (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)

include hadapt in
omit [SecondCountableTopology X] in
/-- Source a.e. continuous paths give a genuine completed original survival event. -/
theorem measurable_survives (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω)) :
    MeasurableSet (survives Q B z R t) :=
  (CompletedBallExitTime.filtration Q ℱ).le t _
    ((CompletedBallExitTime.isStoppingTime Q B ℱ hadapt z z R hc).measurableSet_gt t)

include hadapt in
omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The actual original horizon state stays measurable after genuine completion. -/
theorem measurable_horizon :
    Measurable (fun ω : NullMeasurableSpace Ω Q ↦ B t (PAM.ProbabilityCompletion.forget Q ω)) :=
  ((hadapt t).mono (ℱ.le t) le_rfl).comp (PAM.ProbabilityCompletion.measurable_forget Q)

include hadapt in
omit [SecondCountableTopology X] [BorelSpace X] in
/-- The actual killed law has exactly the original survival mass. -/
theorem mass : law Q B z R t univ = Q.completion (survives Q B z R t) := by
  rw [law, Measure.map_apply (measurable_horizon Q ℱ B hadapt t) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]

include hadapt in
omit [SecondCountableTopology X] [BorelSpace X] in
/-- Actual original probability laws give genuine killed subprobability mass. -/
theorem mass_le_one [IsProbabilityMeasure Q] : law Q B z R t univ ≤ 1 := by
  rw [mass Q ℱ B hadapt z R t]
  exact prob_le_one

include hadapt in
omit [SecondCountableTopology X] [BorelSpace X] in
/-- Integrating against the ACTUAL killed law is the literal surviving-path integral. -/
theorem integral_law (f : X → ℝ) (hf : Measurable f) :
    (∫ v, f v ∂law Q B z R t) =
      ∫ ω in survives Q B z R t, f (B t (PAM.ProbabilityCompletion.forget Q ω)) ∂Q.completion := by
  exact integral_map (measurable_horizon Q ℱ B hadapt t).aemeasurable hf.aestronglyMeasurable

omit mΩ [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- A surviving path lies inside the actual ball, directly from its original first-hit infimum. -/
theorem state_mem_ball (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) (ω : Ω)
    (h : (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω) :
    B t ω ∈ Metric.ball z R := by
  change dist (B t ω) z < R
  apply lt_of_not_ge
  intro hR
  have ht : t ∈ ContinuousBallExitTime.hitSet B z R ω := hR
  have hne : (ContinuousBallExitTime.hitSet B z R ω).Nonempty := ⟨t, ht⟩
  have hle : ContinuousBallExitTime.firstHit B z R ω ≤ (t : WithTop ℝ≥0) := by
    rw [ContinuousBallExitTime.firstHit, ite_eq_left hne]
    exact WithTop.coe_le_coe.mpr
      (csInf_le (show BddBelow (ContinuousBallExitTime.hitSet B z R ω) from
        ⟨0, fun _ _ ↦ bot_le⟩) ht)
  exact (not_le_of_gt h) hle

include hadapt in
omit [SecondCountableTopology X] in
/-- The ACTUAL killed law is carried by the original OPEN ball, including all boundary cases. -/
theorem outside_eq_zero : law Q B z R t (Metric.ball z R)ᶜ = 0 := by
  have hA : MeasurableSet (Metric.ball z R)ᶜ := Metric.isOpen_ball.measurableSet.compl
  rw [law, Measure.map_apply (measurable_horizon Q ℱ B hadapt t) hA,
    Measure.restrict_apply ((measurable_horizon Q ℱ B hadapt t) hA)]
  have he : (fun ω : NullMeasurableSpace Ω Q ↦ B t (PAM.ProbabilityCompletion.forget Q ω)) ⁻¹'
      (Metric.ball z R)ᶜ ∩ survives Q B z R t = ∅ := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hω hs
    exact hω (state_mem_ball B z R t (PAM.ProbabilityCompletion.forget Q ω) hs)
  rw [he, measure_empty]

end BCCK.BallKilledLaw
