module

public import PAM.TransitionOperator

/-!
# Nonnegative physical vertex functions in the weighted Hilbert space

The cone is defined through `value`, rather than the stored mass-scaled coordinates.
Its closedness uses each existing bounded physical evaluation separately. The original
normalized transition preserves the cone by its finite-row formula and nonnegative weights.
-/

@[expose] public section

open scoped BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Every physical vertex value is real and nonnegative. -/
def PhysicallyNonnegative (u : G.Hilbert) : Prop :=
  ∀ x, (G.value u x).im = 0 ∧ 0 ≤ (G.value u x).re

/-- The zero vector has nonnegative physical values. -/
theorem physicallyNonnegative_zero : G.PhysicallyNonnegative 0 := by
  intro x
  simp [value]

/-- The physical nonnegative cone is closed under addition. -/
theorem physicallyNonnegative_add {u v : G.Hilbert}
    (hu : G.PhysicallyNonnegative u) (hv : G.PhysicallyNonnegative v) :
    G.PhysicallyNonnegative (u + v) := by
  intro x
  have he : G.value (u + v) x = G.value u x + G.value v x := by
    simp only [← G.pointEvaluation_apply, map_add]
  rw [he, Complex.add_im, Complex.add_re]
  exact ⟨by simp [(hu x).1, (hv x).1], add_nonneg (hu x).2 (hv x).2⟩

/-- Nonnegative real scalar multiples remain physically nonnegative. -/
theorem physicallyNonnegative_smul (c : ℝ) (hc : 0 ≤ c) {u : G.Hilbert}
    (hu : G.PhysicallyNonnegative u) : G.PhysicallyNonnegative (c • u) := by
  intro x
  have he : G.value (c • u) x = c • G.value u x := by
    simpa only [G.pointEvaluation_apply] using (G.pointEvaluation x).map_smul_of_tower c u
  rw [he]
  simpa only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, (hu x).1, mul_zero] using
    And.intro (rfl : (0 : ℝ) = 0) (mul_nonneg hc (hu x).2)

/-- Finite sums of physically nonnegative vectors remain in the cone. -/
theorem physicallyNonnegative_finset_sum {ι : Type*} (s : Finset ι) (f : ι → G.Hilbert)
    (hf : ∀ i ∈ s, G.PhysicallyNonnegative (f i)) :
    G.PhysicallyNonnegative (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.physicallyNonnegative_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact G.physicallyNonnegative_add (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- The cone of physically real nonnegative functions is closed in Hilbert norm. -/
theorem isClosed_physicallyNonnegative : IsClosed {u : G.Hilbert | G.PhysicallyNonnegative u} := by
  simp only [PhysicallyNonnegative, Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  exact (isClosed_eq (Complex.continuous_im.comp (G.continuous_value x))
    continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp (G.continuous_value x)))

/-- The original normalized transition preserves nonnegative physical values. -/
theorem physicallyNonnegative_transitionOperator {u : G.Hilbert}
    (hu : G.PhysicallyNonnegative u) : G.PhysicallyNonnegative (G.transitionOperator u) := by
  intro x
  rw [G.value_transitionOperator, transitionAction]
  simp only [Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  constructor
  · apply Finset.sum_eq_zero
    intro y _
    simp [(hu y).1]
  · apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (G.transition_nonneg x y) (hu y).2

/-- Every nonnegative integral power of the transition preserves the physical cone. -/
theorem physicallyNonnegative_transitionOperator_pow (n : ℕ) {u : G.Hilbert}
    (hu : G.PhysicallyNonnegative u) :
    G.PhysicallyNonnegative ((G.transitionOperator ^ n) u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ']
    exact G.physicallyNonnegative_transitionOperator ih

end

end PAM.LocallyFiniteGraph.WeightedGraph
