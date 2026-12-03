module

public import BCCK.BallSurvivalProbability

/-! # The literal source positive-time exit and original killed probability

The paper defines exit using t>0. Its extended infimum is defined literally
here, with infinity for no exit. Starting inside DERIVES equality with the
constructed closed-threshold first hit, without assuming a target stopping
identity. The actual killed-law probability is also written under the SAME raw
original starting law, with no original completeness premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.PositiveExitTime
variable {X Ω : Type*} [MetricSpace X]

/-- The literal source set of strictly positive times outside the original open ball. -/
def times (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (ω : Ω) : Set ℝ≥0 :=
  {t | 0 < t ∧ B t ω ∉ Metric.ball z R}

/-- The source infimum exit, with the genuine no-exit value infinity. -/
def exit (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  if (times B z R ω).Nonempty then (sInf (times B z R ω) : ℝ≥0) else ⊤

/-- Strict initial inside-state DERIVES equality with the actual constructed first hit. -/
theorem eq_firstHit (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (ω : Ω)
    (hstart : dist (B 0 ω) z < R) : exit B z R ω = ContinuousBallExitTime.firstHit B z R ω := by
  have hs : times B z R ω = ContinuousBallExitTime.hitSet B z R ω := by
    rw [ContinuousBallExitTime.hitSet_eq_positive B z R ω hstart]
    ext t
    simp only [times, Set.mem_ofPred_eq, Metric.mem_ball, not_lt]
  simp only [exit, ContinuousBallExitTime.firstHit, hs]

variable [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A.e. initial inside-state identifies the SAME source positive exit under the original law. -/
theorem ae_eq_firstHit (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ)
    (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < R) :
    exit B z R =ᵐ[Q] ContinuousBallExitTime.firstHit B z R :=
  hstart.mono (fun ω hω ↦ eq_firstHit B z R ω hω)

/-- Actual killed core probability equals the ORIGINAL survival/return probability. -/
theorem killed_real_eq (Q : Measure Ω) [IsProbabilityMeasure Q]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (z : X) (R ρ : ℝ) (t : ℝ≥0) :
    (BallKilledLaw.law Q B z R t).real (Metric.ball z ρ) =
      Q.real {ω | (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ∧
        B t ω ∈ Metric.ball z ρ} := by
  have hm := BallKilledLaw.measurable_horizon Q ℱ B hadapt t
  rw [BallKilledLaw.law, map_measureReal_apply hm Metric.isOpen_ball.measurableSet,
    measureReal_restrict_apply (hm Metric.isOpen_ball.measurableSet)]
  change Q.real {ω | B t ω ∈ Metric.ball z ρ ∧
    (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω} = _
  congr 1
  ext ω
  exact and_comm

end BCCK.PositiveExitTime
