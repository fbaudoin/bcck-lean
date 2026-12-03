module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting and clipping a nonexplosive sequence of arrival times

These deterministic results are instantiated by the actual exponential
waiting sequence. The convention counts an arrival at its time, so intervals
of constant count are [S_n,S_{n+1}).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.ArrivalClock

variable (A : ℕ → ℝ≥0) (hA : ∀ t : ℝ≥0, ∃ n, t < A (n + 1))

/-- The finite number of arrivals by t, including an arrival exactly at t. -/
def count (t : ℝ≥0) : ℕ := Nat.find (hA t)

/-- The next arrival lies strictly after the observation time. -/
theorem count_upper (t : ℝ≥0) : t < A (count A hA t + 1) := Nat.find_spec (hA t)

/-- The current arrival lies at or before the observation time. -/
theorem count_lower (hzero : A 0 = 0) (t : ℝ≥0) : A (count A hA t) ≤ t := by
  cases hn : count A hA t with
  | zero => simp [hzero]
  | succ n =>
    apply le_of_not_gt
    exact Nat.find_min (hA t) (by change n < count A hA t; omega)

/-- The count is characterized by its two consecutive arrival endpoints. -/
theorem count_eq_iff (hzero : A 0 = 0) (hmono : StrictMono A) (t : ℝ≥0) (n : ℕ) :
    count A hA t = n ↔ A n ≤ t ∧ t < A (n + 1) := by
  constructor
  · intro h
    simpa [h] using And.intro (count_lower A hA hzero t) (count_upper A hA t)
  · rintro ⟨hl, hu⟩
    apply Nat.le_antisymm
    · exact Nat.find_min' (hA t) hu
    · by_contra hn
      have hn' : count A hA t + 1 ≤ n := by omega
      exact (not_lt_of_ge (hl.trans' (hmono.monotone hn'))) (count_upper A hA t)

/-- The common counting path is nondecreasing. -/
theorem monotone_count (hzero : A 0 = 0) (hmono : StrictMono A) :
    Monotone (count A hA) := by
  intro s t hst
  by_contra h
  have hn : count A hA t + 1 ≤ count A hA s := by omega
  exact (not_lt_of_ge ((hmono.monotone hn).trans
    ((count_lower A hA hzero s).trans hst))) (count_upper A hA t)

/-- Measurable arrival times give a jointly measurable finite count. -/
theorem measurable_count {S : Type*} [MeasurableSpace S]
    (B : S → ℕ → ℝ≥0) (hB : ∀ z t, ∃ n, t < B z (n + 1))
    (hm : ∀ n, Measurable (fun z ↦ B z n)) :
    Measurable (fun p : ℝ≥0 × S ↦ count (B p.2) (hB p.2) p.1) :=
  measurable_find (fun p : ℝ≥0 × S ↦ hB p.2 p.1) (fun n ↦
    measurableSet_lt measurable_fst ((hm (n + 1)).comp measurable_snd))

/-- Clipping an arrival at the observation horizon. -/
def cut (t : ℝ≥0) (n : ℕ) : ℝ≥0 := min t (A n)

/-- The clipped clock remains nondecreasing. -/
theorem monotone_cut (hmono : Monotone A) (t : ℝ≥0) : Monotone (cut A t) :=
  fun _ _ hij ↦ min_le_min_left t (hmono hij)

/-- The actual finite interval lengths sum to the entire observation horizon. -/
theorem sum_durations (hzero : A 0 = 0) (t : ℝ≥0) :
    ∑ i ∈ Finset.range (count A hA t + 1),
      ((cut A t (i + 1) : ℝ) - cut A t i) = t := by
  have hs (n : ℕ) :
      ∑ i ∈ Finset.range n, ((cut A t (i + 1) : ℝ) - cut A t i) =
        (cut A t n : ℝ) - cut A t 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hs]
  simp [cut, hzero, min_eq_left (count_upper A hA t).le]

end PAM.ArrivalClock
