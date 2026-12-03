module

public import PAM.WeightedL2Embedding
public import PAM.TransitionFinsupp

/-!
# Weighted contraction of the normalized transition action

The row estimate uses the original nonnegative transition probabilities. Reversibility and
the full original column masses then give contraction in the weighted Hilbert norm, with
all boundary contributions retained and without uniform bounds on the vertex masses.
-/

@[expose] public section

open scoped BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Each normalized row satisfies the weighted squared-norm Jensen bound. -/
theorem transitionAction_norm_sq_le (f : V → ℂ) (x : V) :
    ‖G.transitionAction f x‖ ^ 2 ≤
      ∑ y ∈ G.neighbors x, G.transition x y * ‖f y‖ ^ 2 := by
  have hn : ‖∑ y ∈ G.neighbors x, (G.transition x y : ℂ) * f y‖ ≤
      ∑ y ∈ G.neighbors x, G.transition x y * ‖f y‖ := by
    simpa only [norm_mul, Complex.norm_of_nonneg (G.transition_nonneg x _)] using
      norm_sum_le (G.neighbors x) (fun y ↦ (G.transition x y : ℂ) * f y)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (G.neighbors x)
    (r := fun y ↦ G.transition x y * ‖f y‖)
    (f := fun y ↦ G.transition x y)
    (g := fun y ↦ G.transition x y * ‖f y‖ ^ 2)
    (fun y _ ↦ G.transition_nonneg x y)
    (fun y _ ↦ mul_nonneg (G.transition_nonneg x y) (sq_nonneg _))
    (fun y _ ↦ by ring_nf; exact le_refl _)
  rw [G.sum_transition, one_mul] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc

private theorem mass_mul_transitionAction_norm_sq_le (f : V →₀ ℂ) (x : V) :
    G.mass x * ‖G.transitionAction f x‖ ^ 2 ≤
      ∑ y ∈ f.support, G.conductance x y * ‖f y‖ ^ 2 := by
  classical
  apply (mul_le_mul_of_nonneg_left (G.transitionAction_norm_sq_le f x)
    (G.mass_pos x).le).trans_eq
  change G.mass x * (∑ y ∈ G.neighbors x, G.transition x y * ‖f y‖ ^ 2) = _
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, G.mass_mul_transition]
  apply Finset.sum_congr_of_eq_on_inter
  · intro y _ hy
    simp [Finsupp.notMem_support_iff.mp hy]
  · intro y _ hy
    simp [G.conductance_eq_zero_of_not_mem_neighbors hy]
  · intro y _ _
    rfl

private theorem sum_conductance_halo (f : V →₀ ℂ) {y : V} (hy : y ∈ f.support) :
    (∑ x ∈ G.halo f.support, G.conductance x y) = G.mass y := by
  classical
  simp_rw [G.symmetric _ y]
  change (∑ x ∈ G.halo f.support, G.conductance y x) =
    ∑ x ∈ G.neighbors y, G.conductance y x
  symm
  apply Finset.sum_subset (G.neighbors_subset_halo hy)
  intro x _ hx
  exact G.conductance_eq_zero_of_not_mem_neighbors hx

/-- The normalized transition contracts the original weighted squared norm on finite tests. -/
theorem norm_finiteEmbedding_transitionFinsupp_sq_le (f : V →₀ ℂ) :
    ‖G.finiteEmbedding (G.transitionFinsupp f)‖ ^ 2 ≤ ‖G.finiteEmbedding f‖ ^ 2 := by
  classical
  rw [G.norm_finiteEmbedding_sq, G.norm_finiteEmbedding_sq]
  rw [Finsupp.sum_of_support_subset _ (G.support_transitionFinsupp_subset_halo f)
    (fun x a ↦ G.mass x * ‖a‖ ^ 2) (by intro x _; simp)]
  simp_rw [G.transitionFinsupp_apply]
  calc
    _ ≤ ∑ x ∈ G.halo f.support, ∑ y ∈ f.support,
        G.conductance x y * ‖f y‖ ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ G.mass_mul_transitionAction_norm_sq_le f x
    _ = ∑ y ∈ f.support, G.mass y * ‖f y‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [← Finset.sum_mul, G.sum_conductance_halo f hy]
    _ = _ := rfl

/-- The finite-support transition is a contraction for the weighted Hilbert embedding. -/
theorem norm_finiteEmbedding_transitionFinsupp_le (f : V →₀ ℂ) :
    ‖G.finiteEmbedding (G.transitionFinsupp f)‖ ≤ ‖G.finiteEmbedding f‖ := by
  nlinarith [G.norm_finiteEmbedding_transitionFinsupp_sq_le f,
    norm_nonneg (G.finiteEmbedding (G.transitionFinsupp f)), norm_nonneg (G.finiteEmbedding f)]

end

end PAM.LocallyFiniteGraph.WeightedGraph
