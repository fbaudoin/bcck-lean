module

public import Mathlib.Analysis.Real.Sqrt

/-! # A strictly contracting time length for any finite nonnegative coefficient bounds -/

@[expose] public section
open scoped NNReal

namespace BCCK.FiniteVolterraSmallLength

theorem exists_positive (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ T : ℝ≥0, 0 < T ∧ (T:ℝ)*A + Real.sqrt T * B < 1 := by
  let d := 2*(1+A+B)
  have hd : 0 < d := mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one hA) hB)
  let q := (1:ℝ)/d
  have hq : 0 < q := div_pos one_pos hd
  have hq1 : q ≤ 1 := (div_le_one hd).mpr (by dsimp [d]; linarith)
  let T : ℝ≥0 := ⟨q^2, sq_nonneg q⟩
  refine ⟨T, ?_, ?_⟩
  · change (0:ℝ) < q^2
    positivity
  change q^2 * A + Real.sqrt (q^2) * B < 1
  rw [Real.sqrt_sq hq.le]
  have hsq : q^2 ≤ q := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hq1 hq.le).trans_eq (one_mul q)
  calc
    q^2 * A + q * B ≤ q * A + q * B :=
      add_le_add (mul_le_mul_of_nonneg_right hsq hA) le_rfl
    _ = q * (A+B) := by ring
    _ < 1 := by
      dsimp [q]
      rw [one_div_mul_eq_div]
      exact (div_lt_one hd).mpr (by dsimp [d]; linarith)

end BCCK.FiniteVolterraSmallLength
