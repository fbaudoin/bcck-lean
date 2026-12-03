module

public import BCCK.AhlforsMeasure

/-! # The explicit original-measure doubling constant from the Ahlfors bounds -/

@[expose] public section
open MeasureTheory Metric
open scoped ENNReal
noncomputable section

namespace BCCK.AhlforsDoubling

/-- The source ball volume doubling bound, with a literal finite positive constant. -/
theorem measure_ball_double {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (dh c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * r ^ dh) ≤ μ (ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
      μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) (x : X) (r : ℝ) (hr : 0 < r) :
    μ (ball x (2 * r)) ≤ ENNReal.ofReal ((C / c) * (2 : ℝ) ^ dh) * μ (ball x r) := by
  have he : C * (2 * r) ^ dh = ((C / c) * (2 : ℝ) ^ dh) * (c * r ^ dh) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (C * (2 * r) ^ dh) := hupper x (2 * r) (by positivity)
    _ = ENNReal.ofReal ((C / c) * (2 : ℝ) ^ dh) * ENNReal.ofReal (c * r ^ dh) := by
      rw [he, ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by gcongr; exact hlower x r hr

end BCCK.AhlforsDoubling
