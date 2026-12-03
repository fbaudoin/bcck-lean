module

public import PAM.ExponentialSequence

/-!
# Exact first-gap renewal identities for the constructed common clock

All count identities below refer to the existing repaired clock. On the
proved full-measure good event, splitting a positive first gap translates the
arrival sequence and gives the actual renewal count, including arrival endpoints.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators Classical

noncomputable section

namespace PAM.ExponentialRenewal

open ExponentialSequence

/-- Adding a first waiting time translates every subsequent original arrival sum. -/
theorem rawArrival_prepend (r : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    ExponentialClock.rawArrival (prepend r v) (n + 1) =
      r + ExponentialClock.rawArrival v n := by
  simp [ExponentialClock.rawArrival, Finset.sum_range_succ', prepend, add_comm]

/-- A positive first gap and an actual good tail give a good full waiting sequence. -/
theorem good_prepend {r : ℝ} {v : ℕ → ℝ} (hr : 0 < r) (hv : ExponentialClock.good v) :
    ExponentialClock.good (prepend r v) := by
  constructor
  · intro n
    cases n with
    | zero => exact hr
    | succ n => exact hv.1 n
  · intro m
    obtain ⟨n, hn⟩ := hv.2 m
    exact ⟨n + 1, by rw [rawArrival_prepend]; linarith⟩

/-- The actual repaired arrival times retain the first-gap translation on good data. -/
theorem arrival_prepend {r : ℝ} {v : ℕ → ℝ} (hr : 0 < r) (hv : ExponentialClock.good v)
    (n : ℕ) :
    (ExponentialClock.arrival (prepend r v) (n + 1) : ℝ) =
      r + ExponentialClock.arrival v n := by
  simp only [ExponentialClock.arrival, good_prepend hr hv, hv, ite_true,
    rawArrival_prepend, Real.coe_toNNReal _ (ExponentialClock.rawArrival_nonneg hv _),
    Real.coe_toNNReal _ (add_nonneg hr.le (ExponentialClock.rawArrival_nonneg hv n))]

/-- Before the first gap the actual common count is zero. -/
theorem count_prepend_zero {r : ℝ} {v : ℕ → ℝ} (hr : 0 < r)
    (hv : ExponentialClock.good v) (t : ℝ≥0) (ht : (t : ℝ) < r) :
    ExponentialClock.count t (prepend r v) = 0 := by
  apply (ExponentialClock.count_eq_iff t _ 0).mpr
  refine ⟨by simp [ExponentialClock.arrival_zero], ?_⟩
  apply (NNReal.coe_lt_coe).mp
  simpa only [arrival_prepend hr hv, ExponentialClock.arrival_zero, NNReal.coe_zero, add_zero]
    using ht

/-- After the first gap, the actual count is one plus the translated untouched tail count. -/
theorem count_prepend_succ {r : ℝ} {v : ℕ → ℝ} (hr : 0 < r)
    (hv : ExponentialClock.good v) (t : ℝ≥0) (ht : r ≤ t) :
    ExponentialClock.count t (prepend r v) =
      ExponentialClock.count (t - r.toNNReal) v + 1 := by
  have hrt : r.toNNReal ≤ t := by
    apply (NNReal.coe_le_coe).mp
    simpa only [Real.coe_toNNReal _ hr.le] using ht
  have hlow := ArrivalClock.count_lower (ExponentialClock.arrival v)
    (ExponentialClock.unbounded v) (ExponentialClock.arrival_zero v) (t - r.toNNReal)
  have hupp := ArrivalClock.count_upper (ExponentialClock.arrival v)
    (ExponentialClock.unbounded v) (t - r.toNNReal)
  apply (ExponentialClock.count_eq_iff t _ _).mpr
  constructor
  · apply (NNReal.coe_le_coe).mp
    rw [arrival_prepend hr hv]
    have hl : (ExponentialClock.arrival v
        (ExponentialClock.count (t - r.toNNReal) v) : ℝ) ≤ (t : ℝ) - r := by
      simpa only [ExponentialClock.count, NNReal.coe_sub hrt, Real.coe_toNNReal _ hr.le] using
        (NNReal.coe_le_coe.mpr hlow)
    linarith
  · apply (NNReal.coe_lt_coe).mp
    rw [arrival_prepend hr hv]
    have hu : (t : ℝ) - r < ExponentialClock.arrival v
        (ExponentialClock.count (t - r.toNNReal) v + 1) := by
      simpa only [ExponentialClock.count, NNReal.coe_sub hrt, Real.coe_toNNReal _ hr.le] using
        (NNReal.coe_lt_coe.mpr hupp)
    linarith

/-- The exact positive-count event is the first-gap/tail renewal event. -/
theorem count_prepend_eq_succ_iff {r : ℝ} {v : ℕ → ℝ} (hr : 0 < r)
    (hv : ExponentialClock.good v) (t : ℝ≥0) (n : ℕ) :
    ExponentialClock.count t (prepend r v) = n + 1 ↔
      r ≤ t ∧ ExponentialClock.count (t - r.toNNReal) v = n := by
  by_cases ht : r ≤ t
  · rw [count_prepend_succ hr hv t ht]
    simp [ht]
  · rw [count_prepend_zero hr hv t (lt_of_not_ge ht)]
    simp [ht]

end PAM.ExponentialRenewal
