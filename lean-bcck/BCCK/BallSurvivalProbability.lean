module

public import BCCK.BallSurvivalIntegralLimit
public import BCCK.BallKilledLaw

/-! # The literal original survival/return integral IS the actual killed probability

Genuine target integrability is derived before transporting its integral through
the actual original-law completion. A.e. continuous original paths identify the
whole-interval strict-occupancy bit with the actual first-exit event. The result
is the actual killed path law of the SAME process, not a named candidate kernel.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalProbability
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
  (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h)

include hadapt hc hh in
/-- The actual raw original target has a GENUINE integral, equal to the true killed probability. -/
theorem integral_target :
    (∫ ω, BallSurvivalIntegralLimit.target B z R ρ h 0 ω ∂Q) =
      (BallKilledLaw.law Q B z R h).real (Metric.ball z ρ) := by
  have hB : ∀ u, Measurable (B u) := fun u ↦ (hadapt u).mono (ℱ.le u) le_rfl
  have hi : Integrable (BallSurvivalIntegralLimit.target B z R ρ h 0) Q := by
    have hhI := BallSurvivalIntegralLimit.integrable_target B hB z R ρ h hh 0 Q
      (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp) hc
    simpa only [one_mul] using hhI
  let E : Set (NullMeasurableSpace Ω Q) := BallKilledLaw.survives Q B z R h ∩
    {ω | dist (B h (PAM.ProbabilityCompletion.forget Q ω)) z < ρ}
  have hcore : MeasurableSet {ω : NullMeasurableSpace Ω Q |
      dist (B h (PAM.ProbabilityCompletion.forget Q ω)) z < ρ} :=
    (BallKilledLaw.measurable_horizon Q ℱ B hadapt h) Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E :=
    (BallKilledLaw.measurable_survives Q ℱ B hadapt z R h hc).inter hcore
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun u ↦ B u (PAM.ProbabilityCompletion.forget Q ω)) := by
    change ∀ᵐ ω ∂Q, Continuous (fun u ↦ B u ω)
    exact hc
  have hbit : (fun ω : NullMeasurableSpace Ω Q ↦
      BallSurvivalIntegralLimit.target B z R ρ h 0 (PAM.ProbabilityCompletion.forget Q ω)) =ᵐ[
        Q.completion] E.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hgood] with ω hω
    simp only [BallSurvivalIntegralLimit.target, zero_add, Set.indicator_apply,
      E, Set.mem_inter_iff, BallKilledLaw.survives, Set.mem_ofPred_eq]
    have hs := BallSurvivalPathLimit.survives_iff B
      (PAM.ProbabilityCompletion.forget Q ω) hω z R h
    split_ifs <;> tauto

  have hcompletion : (∫ ω : NullMeasurableSpace Ω Q,
      BallSurvivalIntegralLimit.target B z R ρ h 0 (PAM.ProbabilityCompletion.forget Q ω)
        ∂Q.completion) = ∫ ω, BallSurvivalIntegralLimit.target B z R ρ h 0 ω ∂Q :=
    PAM.ProbabilityCompletion.integral_eq Q hi.aestronglyMeasurable
  calc
    _ = ∫ ω : NullMeasurableSpace Ω Q, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q.completion :=
      hcompletion.symm.trans (integral_congr_ae hbit)
    _ = Q.completion.real E := by
      rw [integral_indicator_const _ hE]
      simp only [smul_eq_mul, mul_one]
    _ = _ := by
      rw [BallKilledLaw.law, map_measureReal_apply
        (BallKilledLaw.measurable_horizon Q ℱ B hadapt h) Metric.isOpen_ball.measurableSet,
        measureReal_restrict_apply ((BallKilledLaw.measurable_horizon Q ℱ B hadapt h)
          Metric.isOpen_ball.measurableSet)]
      congr 1
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball,
        and_comm]

end BCCK.BallSurvivalProbability
