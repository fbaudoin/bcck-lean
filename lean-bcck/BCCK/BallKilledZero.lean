module

public import BCCK.BallKilledKernel
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The actual killed law at zero is the restricted identity

AE initial state and AE continuous original paths imply that the zero-time killed
law is the Dirac mass at an interior starting point and zero otherwise. The proof
uses the actual completed surviving-path law, without raw completeness.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BallKilledZero
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
  (x : X) (hx : ∀ᵐ ω ∂Q, B 0 ω = x) (z : X) (R : ℝ)

include hadapt hc hx in
theorem integral (f : X → ℝ) (hf : Measurable f) :
    (∫ v, f v ∂BallKilledLaw.law Q B z R 0) = if x ∈ Metric.ball z R then f x else 0 := by
  have hS := BallKilledLaw.measurable_survives Q ℱ B hadapt z R 0 hc
  rw [BallKilledLaw.integral_law Q ℱ B hadapt z R 0 f hf, ← integral_indicator hS]
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun u ↦ B u (PAM.ProbabilityCompletion.forget Q ω)) ∧
      B 0 (PAM.ProbabilityCompletion.forget Q ω) = x := by
    change ∀ᵐ ω ∂Q, Continuous (fun u ↦ B u ω) ∧ B 0 ω = x
    exact hc.and hx
  calc
    _ = ∫ _ω : NullMeasurableSpace Ω Q,
        (if x ∈ Metric.ball z R then f x else 0) ∂Q.completion := by
      apply integral_congr_ae
      filter_upwards [hgood] with ω hω
      have hs : ω ∈ BallKilledLaw.survives Q B z R 0 ↔ x ∈ Metric.ball z R := by
        change (0 : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R _ ↔ _
        have he := BallSurvivalPathLimit.survives_iff B _ hω.1 z R 0
        simpa only [WithTop.coe_zero, le_zero_iff, forall_eq, hω.2, Metric.mem_ball] using he
      by_cases hi : x ∈ Metric.ball z R <;>
        simp only [Set.indicator_apply, hs, hi, ite_true, ite_false, hω.2]
    _ = _ := by simp

include hadapt hc hx in
theorem law : BallKilledLaw.law Q B z R 0 =
    if x ∈ Metric.ball z R then Measure.dirac x else 0 := by
  let : IsFiniteMeasure (BallKilledLaw.law Q B z R 0) :=
    ⟨lt_of_le_of_lt (BallKilledLaw.mass_le_one Q ℱ B hadapt z R 0) ENNReal.one_lt_top⟩
  by_cases hi : x ∈ Metric.ball z R
  · rw [ite_eq_left hi]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral Q ℱ B hadapt hc x hx z R f f.continuous.measurable, ite_eq_left hi,
      integral_dirac]
  · rw [ite_eq_right hi]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral Q ℱ B hadapt hc x hx z R f f.continuous.measurable, ite_eq_right hi,
      integral_zero_measure]

end BCCK.BallKilledZero
