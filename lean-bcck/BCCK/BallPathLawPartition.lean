module

public import BCCK.BallKilledLaw
public import BCCK.BallExitKernelLaw

/-! # Actual open-ball path-law partition with the horizon event retained

Original paths are partitioned into survival, strict pre-horizon exit and exit
at the horizon. Only that last contribution disappears AFTER restriction to
the OPEN ball, by the proved boundary state. The event itself need not be null.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallPathLawPartition
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- The original horizon law on the ball equals surviving law plus actual pre-exit law. -/
theorem restrict_ball (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < R) :
    ((Q.completion.map (fun ω ↦ B t (PAM.ProbabilityCompletion.forget Q ω))).restrict
      (Metric.ball z R)) = BallKilledLaw.law Q B z R t +
        (BallExitKernelLaw.law Q B z R t).restrict (Metric.ball z R) := by
  let Ωc := NullMeasurableSpace Ω Q
  let forget := PAM.ProbabilityCompletion.forget Q
  let g : Ωc → X := fun ω ↦ B t (forget ω)
  let A := BallKilledLaw.survives Q B z R t
  let E := BallExitKernel.before Q B z R t
  have hg := BallKilledLaw.measurable_horizon Q ℱ B hadapt t
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  have hball : MeasurableSet (Metric.ball z R) := Metric.isOpen_ball.measurableSet
  have hall : ∀ᵐ ω : Ωc ∂Q.completion,
      Continuous (fun s : ℝ≥0 ↦ B s (forget ω)) ∧ dist (B 0 (forget ω)) z < R := by
    change ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω) ∧ dist (B 0 ω) z < R
    exact hc.and hstart
  apply Measure.ext
  intro S hS
  have hL : ((Q.completion.map g).restrict (Metric.ball z R)) S =
      Q.completion (g ⁻¹' (S ∩ Metric.ball z R)) := by
    rw [Measure.restrict_apply hS, Measure.map_apply hg (hS.inter hball)]
  have hK : BallKilledLaw.law Q B z R t S = Q.completion (g ⁻¹' S ∩ A) := by
    rw [BallKilledLaw.law, Measure.map_apply hg hS, Measure.restrict_apply (hg hS)]
  have hP : ((BallExitKernelLaw.law Q B z R t).restrict (Metric.ball z R)) S =
      Q.completion (g ⁻¹' (S ∩ Metric.ball z R) ∩ E) := by
    rw [Measure.restrict_apply hS, BallExitKernelLaw.law,
      Measure.map_apply hg (hS.inter hball), Measure.restrict_apply (hg (hS.inter hball))]
  rw [add_apply, hL, hK, hP]
  have he : g ⁻¹' (S ∩ Metric.ball z R) =ᵐ[Q.completion]
      (g ⁻¹' S ∩ A) ∪ (g ⁻¹' (S ∩ Metric.ball z R) ∩ E) := by
    filter_upwards [hall] with ω hω
    apply propext
    change (g ω ∈ S ∧ g ω ∈ Metric.ball z R) ↔
      ((g ω ∈ S ∧ (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R (forget ω)) ∨
        ((g ω ∈ S ∧ g ω ∈ Metric.ball z R) ∧
          ContinuousBallExitTime.firstHit B z R (forget ω) < (t : WithTop ℝ≥0)))
    constructor
    · intro hv
      by_cases hpre : ContinuousBallExitTime.firstHit B z R (forget ω) < (t : WithTop ℝ≥0)
      · exact Or.inr ⟨hv, hpre⟩
      · by_cases hpost : (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R (forget ω)
        · exact Or.inl ⟨hv.1, hpost⟩
        · have hhit := le_antisymm (le_of_not_gt hpost) (le_of_not_gt hpre)
          have hb := BallExitHorizon.boundary B z R t (forget ω) hω.1 hω.2 hhit
          exact False.elim ((not_lt_of_ge hb.ge) hv.2)
    · rintro (⟨hv, hpost⟩ | ⟨hv, _⟩)
      · exact ⟨hv, BallKilledLaw.state_mem_ball B z R t (forget ω) hpost⟩
      · exact hv
  have hd : Disjoint (g ⁻¹' S ∩ A) (g ⁻¹' (S ∩ Metric.ball z R) ∩ E) := by
    apply Set.disjoint_left.mpr
    intro ω hA hE'
    have ha : (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R (forget ω) := hA.2
    have he' : ContinuousBallExitTime.firstHit B z R (forget ω) < (t : WithTop ℝ≥0) := hE'.2
    exact lt_asymm ha he'
  rw [measure_congr he, measure_union hd ((hg (hS.inter hball)).inter hE)]

end BCCK.BallPathLawPartition
