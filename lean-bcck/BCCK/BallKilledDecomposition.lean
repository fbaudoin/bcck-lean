module

public import BCCK.BallKilledLaw
public import BCCK.BallExitKernel

/-! # Actual killed-law decomposition with the exit-at-horizon event retained

The original completed path law is partitioned into survival, pre-horizon exit,
and exit exactly at the horizon. Continuous paths and an inside start force
that last state onto the boundary; tests vanishing outside the OPEN ball give
zero there. No claim that the boundary event is null is used.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallKilledDecomposition
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- The ACTUAL killed path law and true pre-exit event decompose original interior tests. -/
theorem integral (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (z : X) (R : ℝ) (t : ℝ≥0)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < R)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hb : ∀ v, ‖f v‖ ≤ C)
    (hzero : ∀ v, R ≤ dist v z → f v = 0) :
    (∫ ω : NullMeasurableSpace Ω Q, f (B t (PAM.ProbabilityCompletion.forget Q ω))
      ∂Q.completion) = (∫ v, f v ∂BallKilledLaw.law Q B z R t) +
      ∫ ω in BallExitKernel.before Q B z R t,
        f (B t (PAM.ProbabilityCompletion.forget Q ω)) ∂Q.completion := by
  let Ωc := NullMeasurableSpace Ω Q
  let forget := PAM.ProbabilityCompletion.forget Q
  let F : Ωc → ℝ := fun ω ↦ f (B t (forget ω))
  let A := BallKilledLaw.survives Q B z R t
  let E := BallExitKernel.before Q B z R t
  have hA := BallKilledLaw.measurable_survives Q ℱ B hadapt z R t hc
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  have hFi : Integrable F Q.completion := Integrable.of_bound
    (hf.measurable.comp (BallKilledLaw.measurable_horizon Q ℱ B hadapt t)).aestronglyMeasurable
    C (Eventually.of_forall (fun ω ↦ hb _))
  have hall : ∀ᵐ ω : Ωc ∂Q.completion,
      Continuous (fun s : ℝ≥0 ↦ B s (forget ω)) ∧ dist (B 0 (forget ω)) z < R := by
    change ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω) ∧ dist (B 0 ω) z < R
    exact hc.and hstart
  have he : F =ᵐ[Q.completion] (fun ω ↦ A.indicator F ω + E.indicator F ω) := by
    filter_upwards [hall] with ω hω
    simp only [A, E, BallKilledLaw.survives, BallExitKernel.before,
      Set.indicator_apply, mem_ofPred_eq]
    by_cases hpre : ContinuousBallExitTime.firstHit B z R
        (PAM.ProbabilityCompletion.forget Q ω) < (t : WithTop ℝ≥0)
    · have hnot : ¬(t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R
          (PAM.ProbabilityCompletion.forget Q ω) :=
        not_lt_of_ge hpre.le
      simp only [ite_eq_left hpre, ite_eq_right hnot, zero_add]
    · by_cases hpost : (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R
          (PAM.ProbabilityCompletion.forget Q ω)
      · simp only [ite_eq_right hpre, ite_eq_left hpost, add_zero]
      · have hhit : ContinuousBallExitTime.firstHit B z R
            (PAM.ProbabilityCompletion.forget Q ω) = (t : WithTop ℝ≥0) :=
          le_antisymm (le_of_not_gt hpost) (le_of_not_gt hpre)
        have hz := BallExitHorizon.test_zero_at_exit B z R t (forget ω) hω.1 hω.2 hhit f hzero
        change F ω = 0 at hz
        simp only [ite_eq_right hpre, ite_eq_right hpost, hz, zero_add]
  rw [BallKilledLaw.integral_law Q ℱ B hadapt z R t f hf.measurable]
  calc
    _ = ∫ ω, A.indicator F ω + E.indicator F ω ∂Q.completion := integral_congr_ae he
    _ = (∫ ω, A.indicator F ω ∂Q.completion) + ∫ ω, E.indicator F ω ∂Q.completion :=
      integral_add (hFi.indicator hA) (hFi.indicator hE)
    _ = _ := by rw [integral_indicator hA, integral_indicator hE]

end BCCK.BallKilledDecomposition
