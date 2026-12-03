module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Exact arithmetic in the fundamental estimate and resistance comparison -/

@[expose] public section

namespace BCCK.SourceMomentArithmetic

/-- On the first half of the time integral the remaining time is at least one half. -/
theorem remaining_time_ge_half (t r : ℝ) (hr : r ≤ t / 2) :
    t / 2 ≤ t - r := by
  linarith

/-- Express the predicted resistance exponent in the parameters of the source
comparison whenever the specified resistance-dimension relation holds. -/
theorem resistance_exponent_eq (d_h d_w D : ℝ) (h : d_h < d_w)
    (hD : D = d_h / (d_w - d_h)) :
    2 + D = 1 + d_w / (d_w - d_h) := by
  rw [hD]
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

end BCCK.SourceMomentArithmetic
