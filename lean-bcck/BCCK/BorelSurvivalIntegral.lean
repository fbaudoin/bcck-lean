module

public import BCCK.BallSurvivalIntegralLimit

/-! # Actual signed-terminal survival limits

Both original-law dominated-convergence passages follow from the proved collar/grid limits by
the measurable bounded terminal weight. No completeness or path-Markov hypothesis is supplied.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BorelSurvivalIntegral
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h) (T : ℝ≥0)
  (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)

def finiteValue (m n : ℕ) (ω : Ω) : ℝ :=
  BallSurvivalIntegralLimit.finiteValue B z R R h hh T m n ω * f (B (T + h) ω)

def innerValue (m : ℕ) (ω : Ω) : ℝ :=
  BallSurvivalIntegralLimit.innerValue B z R R h hh T m ω * f (B (T + h) ω)

def target (ω : Ω) : ℝ :=
  if ∀ u ≤ h, dist (B (T + u) ω) z < R then f (B (T + h) ω) else 0

omit [MeasurableSpace X] [BorelSpace X] mΩ in
theorem target_eq (ω : Ω) :
    target B z R h T f ω =
      BallSurvivalIntegralLimit.target B z R R h T ω * f (B (T + h) ω) := by
  unfold target BallSurvivalIntegralLimit.target
  by_cases hs : ∀ u ≤ h, dist (B (T + u) ω) z < R
  · rw [ite_eq_left hs, ite_eq_left ⟨hs, hs h le_rfl⟩, one_mul]
  · simp only [hs, false_and, ite_false, zero_mul]

variable (Q : Measure Ω) [IsFiniteMeasure Q] (w : Ω → ℝ) (hw : Measurable w)
  (D : ℝ) (hD : 0 ≤ D) (hbw : ∀ ω, ‖w ω‖ ≤ D)

include hB hf hC hb hw hD hbw in
theorem tendsto_inner_integral (m : ℕ) :
    Tendsto (fun n ↦ ∫ ω, w ω * finiteValue B z R h hh T f m n ω ∂Q) atTop
      (𝓝 (∫ ω, w ω * innerValue B z R h hh T f m ω ∂Q)) := by
  have hb' : ∀ ω, ‖w ω * f (B (T + h) ω)‖ ≤ D * C := by
    intro ω
    rw [norm_mul]
    exact mul_le_mul (hbw ω) (hb _) (norm_nonneg _) hD
  have he := BallSurvivalIntegralLimit.tendsto_inner_integral B hB z R R h hh T
    Q (fun ω ↦ w ω * f (B (T + h) ω)) (hw.mul (hf.comp (hB _)))
    (D * C) (mul_nonneg hD hC) hb' m
  simpa only [finiteValue, innerValue, mul_assoc, mul_left_comm, mul_comm] using he

include hB hf hC hb hw hD hbw in
theorem tendsto_target_integral (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω)) :
    Tendsto (fun m ↦ ∫ ω, w ω * innerValue B z R h hh T f m ω ∂Q) atTop
      (𝓝 (∫ ω, w ω * target B z R h T f ω ∂Q)) := by
  have hb' : ∀ ω, ‖w ω * f (B (T + h) ω)‖ ≤ D * C := by
    intro ω
    rw [norm_mul]
    exact mul_le_mul (hbw ω) (hb _) (norm_nonneg _) hD
  have he := BallSurvivalIntegralLimit.tendsto_target_integral B hB z R R h hh T
    Q (fun ω ↦ w ω * f (B (T + h) ω)) (hw.mul (hf.comp (hB _)))
    (D * C) (mul_nonneg hD hC) hb' hc
  simpa only [innerValue, target_eq, mul_assoc, mul_left_comm, mul_comm] using he

include hB hf hC hb hw hD hbw hh in
theorem integrable_target (hc : ∀ᵐ ω ∂Q, Continuous (fun u : ℝ≥0 ↦ B u ω)) :
    Integrable (fun ω ↦ w ω * target B z R h T f ω) Q := by
  have hb' : ∀ ω, ‖w ω * f (B (T + h) ω)‖ ≤ D * C := by
    intro ω
    rw [norm_mul]
    exact mul_le_mul (hbw ω) (hb _) (norm_nonneg _) hD
  have he := BallSurvivalIntegralLimit.integrable_target B hB z R R h hh T
    Q (fun ω ↦ w ω * f (B (T + h) ω)) (hw.mul (hf.comp (hB _)))
    (D * C) (mul_nonneg hD hC) hb' hc
  simpa only [target_eq, mul_assoc, mul_left_comm, mul_comm] using he

end BCCK.BorelSurvivalIntegral
