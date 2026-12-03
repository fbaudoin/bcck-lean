module
public import Mathlib.Probability.Process.Stopping

/-! # Literal positive remaining time on a pre-horizon stopped event

The actual remaining time t−σ is used on {σ<t}; the complement gets positive
fallback1. No zero-time heat density or nullity of {σ=t} is presumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal Classical
noncomputable section
namespace BCCK.PositiveRemainingTime
variable {Ω : Type*}
/-- Literal t−σ before t, with positive fallback1 on the complement. -/
def remaining (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if σ ω < t then t - σ ω else 1

/-- The actual extended remaining time is positive at EVERY sample. -/
theorem pos (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : 0 < remaining σ t ω := by
  by_cases h : σ ω < t
  · simpa only [remaining, ite_eq_left h] using (tsub_pos_iff_lt.mpr h)
  · simp only [remaining, ite_eq_right h, zero_lt_one]

/-- A deterministic bound follows from the actual remaining-time construction. -/
theorem bounded (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : remaining σ t ω ≤ max t 1 := by
  by_cases h : σ ω < t
  · rw [remaining, ite_eq_left h]
    exact tsub_le_self.trans (le_max_left t 1)
  · rw [remaining, ite_eq_right h]
    exact le_max_right t 1

/-- On the actual pre-horizon event, the future state is exactly the horizon state. -/
theorem add_eq (σ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) (h : σ ω < t) :
    σ ω + remaining σ t ω = t := by
  rw [remaining, ite_eq_left h, add_tsub_cancel_of_le h.le]

variable [MeasurableSpace Ω]
/-- Measurability in the original chosen past is preserved by the positive extension. -/
theorem measurable (σ : Ω → ℝ≥0) (hσ : Measurable σ) (t : ℝ≥0) :
    Measurable (remaining σ t) := by
  exact (measurable_const.sub hσ).piecewise (measurableSet_lt hσ measurable_const) measurable_const
end BCCK.PositiveRemainingTime
