module

public import BCCK.BorelSurvivalIntegral
public import BCCK.BallKilledLaw

/-! # Bounded Borel survival averages equal the actual killed-law integral

Actual raw-law integrability precedes the completion transfer. AE continuous original
paths identify strict interval survival with the genuine first-exit event, for every
bounded Borel terminal observable. No completeness of the raw law is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BorelKilledExpectation
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω))
  (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h)
  (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)

include hadapt hc hh hf hC hb in
theorem integral_target :
    (∫ ω, BorelSurvivalIntegral.target B z R h 0 f ω ∂Q) =
      ∫ v, f v ∂BallKilledLaw.law Q B z R h := by
  have hB : ∀ u, Measurable (B u) := fun u ↦ (hadapt u).mono (ℱ.le u) le_rfl
  have hi : Integrable (BorelSurvivalIntegral.target B z R h 0 f) Q := by
    have he := BorelSurvivalIntegral.integrable_target B hB z R h hh 0 f hf C hC hb Q
      (fun _ ↦ 1) measurable_const 1 zero_le_one (fun _ ↦ by simp) hc
    simpa only [one_mul] using he
  have hS := BallKilledLaw.measurable_survives Q ℱ B hadapt z R h hc
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun u ↦ B u (PAM.ProbabilityCompletion.forget Q ω)) := by
    change ∀ᵐ ω ∂Q, Continuous (fun u ↦ B u ω)
    exact hc
  have he : (fun ω : NullMeasurableSpace Ω Q ↦
      BorelSurvivalIntegral.target B z R h 0 f (PAM.ProbabilityCompletion.forget Q ω)) =ᵐ[
        Q.completion] (BallKilledLaw.survives Q B z R h).indicator
          (fun ω ↦ f (B h (PAM.ProbabilityCompletion.forget Q ω))) := by
    filter_upwards [hgood] with ω hω
    simp only [BorelSurvivalIntegral.target, zero_add, Set.indicator_apply,
      BallKilledLaw.survives, Set.mem_ofPred_eq]
    have hs := BallSurvivalPathLimit.survives_iff B
      (PAM.ProbabilityCompletion.forget Q ω) hω z R h
    split_ifs <;> tauto
  have hcompletion := PAM.ProbabilityCompletion.integral_eq Q hi.aestronglyMeasurable
  calc
    _ = ∫ ω : NullMeasurableSpace Ω Q,
        (BallKilledLaw.survives Q B z R h).indicator
          (fun ω ↦ f (B h (PAM.ProbabilityCompletion.forget Q ω))) ω ∂Q.completion :=
      hcompletion.symm.trans (integral_congr_ae he)
    _ = _ := by
      rw [integral_indicator hS, BallKilledLaw.integral_law Q ℱ B hadapt z R h f hf]

end BCCK.BorelKilledExpectation
