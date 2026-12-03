module

public import PAM.PhysicalPositivity
public import PAM.HeatContraction

/-!
# Physical positivity preservation of the heat evolution

The original transition preserves nonnegative physical functions. For nonnegative
time, every term of its operator exponential preserves the closed physical cone.
The norm-convergent series and the existing factorization `Q_t = exp(-t) • exp(tP)`
therefore give positivity of the unchanged heat operator. No kernel is constructed.
-/

@[expose] public section

open scoped BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : NormedAlgebra ℚ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

/-- The transition exponential preserves physical nonnegativity at nonnegative times.
The passage to its infinite series is justified in the Hilbert norm. -/
theorem physicallyNonnegative_exp_transitionOperator (t : ℝ) (ht : 0 ≤ t)
    (u : G.Hilbert) (hu : G.PhysicallyNonnegative u) :
    G.PhysicallyNonnegative (NormedSpace.exp (t • G.transitionOperator) u) := by
  have hp : ∀ n : ℕ, G.PhysicallyNonnegative (((t • G.transitionOperator) ^ n) u) := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_apply] using hu
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      exact G.physicallyNonnegative_smul t ht
        (G.physicallyNonnegative_transitionOperator ih)
  have hs := (ContinuousLinearMap.apply ℂ G.Hilbert u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G.transitionOperator))
  apply G.isClosed_physicallyNonnegative.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply G.physicallyNonnegative_finset_sum
  intro n _
  rw [ContinuousLinearMap.apply_apply, smul_apply]
  exact G.physicallyNonnegative_smul _ (inv_nonneg.mpr (Nat.cast_nonneg _)) (hp n)

/-- The original bounded heat semigroup preserves nonnegative physical functions for `t≥0`.
Nonnegativity includes real-valuedness at every physical vertex. -/
theorem physicallyNonnegative_heatOperator (t : ℝ) (ht : 0 ≤ t)
    (u : G.Hilbert) (hu : G.PhysicallyNonnegative u) :
    G.PhysicallyNonnegative (G.heatOperator t u) := by
  rw [G.heatOperator_eq_exp_transition, smul_apply]
  exact G.physicallyNonnegative_smul _ (Real.exp_pos _).le
    (G.physicallyNonnegative_exp_transitionOperator t ht u hu)

/-- A pointwise statement in the manuscript's physical values, not stored scaled coordinates. -/
theorem value_heatOperator_nonneg (t : ℝ) (ht : 0 ≤ t) (u : G.Hilbert)
    (hu : ∀ x, (G.value u x).im = 0 ∧ 0 ≤ (G.value u x).re) (x : V) :
    (G.value (G.heatOperator t u) x).im = 0 ∧
      0 ≤ (G.value (G.heatOperator t u) x).re :=
  G.physicallyNonnegative_heatOperator t ht u hu x

end

end PAM.LocallyFiniteGraph.WeightedGraph
