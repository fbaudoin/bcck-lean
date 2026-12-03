module

public import PAM.CommonTimeRefinement
public import PAM.HilbertStepEnergy

/-!
# Exact duration sums on a common finite endpoint grid

The original nonnegative Lebesgue measure of an interval overlap is the sum of
the lengths of its contained common-grid cells. Reversed and empty intervals
are included; there is no extra positive-length hypothesis.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal BigOperators

namespace PAM.OrderedWienerTimeOverlap

/-- The contained-cell lengths sum to the original interval measure, including
zero-length and reversed intervals. -/
theorem sum_cells_length {m : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (a b : ℝ≥0)
    (ha : ∃ p ≤ m, t p = a) (hb : ∃ p ≤ m, t p = b) :
    (∑ j : Fin m, if a ≤ t j ∧ t (j.val + 1) ≤ b then
      ((t (j.val + 1) : ℝ) - t j) else 0) =
        HilbertStepEnergy.timeMeasure.real (Ioc a b) := by
  classical
  by_cases hab : a ≤ b
  · rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ if a ≤ t j ∧ t (j + 1) ≤ b then ((t (j + 1) : ℝ) - t j) else 0),
      ← Finset.sum_filter,
      ← CommonTimeRefinement.increment_eq_sum_cells ht ha hb hab (fun s ↦ (s : ℝ)),
      HilbertStepEnergy.timeMeasure_real_Ioc a b hab]
  · have hI : Ioc a b = ∅ := by
      ext s
      simp only [mem_Ioc, mem_empty_iff_false, iff_false]
      intro hs
      exact hab (hs.1.le.trans hs.2)
    rw [hI, measureReal_empty]
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro hj
    exact hab (hj.1.trans ((ht.monotoneOn
      (show j.val ∈ Iic m from j.isLt.le)
      (show j.val + 1 ∈ Iic m from Nat.succ_le_of_lt j.isLt)
      (Nat.le_succ j.val)).trans hj.2))

/-- Common-grid overlap-cell lengths sum to the exact original overlap measure. -/
theorem sum_cells_overlap {m : ℕ} {t : ℕ → ℝ≥0}
    (ht : StrictMonoOn t (Iic m)) (a b c d : ℝ≥0)
    (ha : ∃ p ≤ m, t p = a) (hb : ∃ p ≤ m, t p = b)
    (hc : ∃ p ≤ m, t p = c) (hd : ∃ p ≤ m, t p = d) :
    (∑ j : Fin m, if (a ≤ t j ∧ t (j.val + 1) ≤ b) ∧
        (c ≤ t j ∧ t (j.val + 1) ≤ d) then
      ((t (j.val + 1) : ℝ) - t j) else 0) =
        HilbertStepEnergy.timeMeasure.real (Ioc a b ∩ Ioc c d) := by
  have hmax : ∃ p ≤ m, t p = max a c := by
    rcases le_total a c with h | h
    · simpa only [max_eq_right h] using hc
    · simpa only [max_eq_left h] using ha
  have hmin : ∃ p ≤ m, t p = min b d := by
    rcases le_total b d with h | h
    · simpa only [min_eq_left h] using hb
    · simpa only [min_eq_right h] using hd
  have hI : Ioc a b ∩ Ioc c d = Ioc (max a c) (min b d) := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [hI, ← sum_cells_length ht (max a c) (min b d) hmax hmin]
  apply Finset.sum_congr rfl
  intro j _
  simp only [max_le_iff, le_min_iff]
  congr 1
  apply propext
  tauto

end PAM.OrderedWienerTimeOverlap
