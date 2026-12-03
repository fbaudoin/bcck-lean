module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Finite diagonal contraction on common rectangle grids

The elementary arbitrary-cell pairing contracts two sums of admissible cell
tuples along their common diagonal. The resulting sum factors into the product
of the overlap-cell sums. Empty slot and cell types are included.
-/

@[expose] public section

open scoped Classical BigOperators

namespace PAM.OrderedWienerFiniteSum

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [CommSemiring R]

/-- Pairing only equal cell tuples contracts the two admissible rectangle sums
to independent sums over the contained overlap cells in each slot. -/
theorem sum_admissible_diagonal (A B : ι → κ → Prop) (w : ι → κ → R) :
    (∑ k : ι → κ, ∑ l : ι → κ,
      if (∀ i, A i (k i)) ∧ (∀ i, B i (l i)) then
        (if k = l then ∏ i, w i (k i) else 0) else 0) =
      ∏ i, ∑ j : κ, if A i j ∧ B i j then w i j else 0 := by
  classical
  calc
    _ = ∑ k : ι → κ,
        if (∀ i, A i (k i)) ∧ (∀ i, B i (k i)) then ∏ i, w i (k i) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [Ne.symm hlk]
      · simp
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fintype.prod_ite_zero, forall_and]

end PAM.OrderedWienerFiniteSum
