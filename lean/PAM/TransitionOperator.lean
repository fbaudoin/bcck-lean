module

public import PAM.TransitionContraction
public import PAM.WeightedL2Evaluation
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The normalized transition and generator on weighted complex ℓ²

The finite-support contraction extends uniquely through the existing dense embedding.
All pointwise formulas use physical `value`, not the mass-scaled stored coordinates.
Symmetry extends by continuity and gives self-adjointness on the whole Hilbert space.
No uniform bounds on vertex masses are used. This module does not extend the energy identity.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Topology

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The unique bounded extension of the original normalized finite-support transition. -/
def transitionOperator : G.Hilbert →L[ℂ] G.Hilbert :=
  (G.finiteEmbedding.comp G.transitionFinsupp).extendOfNorm G.finiteEmbedding

/-- The extension agrees with the transition on embedded physical tests. -/
@[simp] theorem transitionOperator_finiteEmbedding (f : V →₀ ℂ) :
    G.transitionOperator (G.finiteEmbedding f) = G.finiteEmbedding (G.transitionFinsupp f) := by
  apply LinearMap.extendOfNorm_eq G.finiteEmbedding_denseRange
  exact ⟨1, fun f ↦ by simpa using G.norm_finiteEmbedding_transitionFinsupp_le f⟩

/-- The normalized transition is a contraction on the entire weighted Hilbert space. -/
theorem norm_transitionOperator_apply_le (u : G.Hilbert) :
    ‖G.transitionOperator u‖ ≤ ‖u‖ := by
  simpa only [transitionOperator, one_mul] using LinearMap.norm_extendOfNorm_apply_le
    (f := G.finiteEmbedding.comp G.transitionFinsupp) G.finiteEmbedding_denseRange 1
    (fun f ↦ by simpa using G.norm_finiteEmbedding_transitionFinsupp_le f) u

/-- The transition operator has operator norm at most one, including on an empty graph. -/
theorem norm_transitionOperator_le : ‖G.transitionOperator‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa using G.norm_transitionOperator_apply_le u

/-- No other continuous complex linear operator extends the same finite-support action. -/
theorem transitionOperator_unique (T : G.Hilbert →L[ℂ] G.Hilbert)
    (hT : ∀ f : V →₀ ℂ, T (G.finiteEmbedding f) =
      G.finiteEmbedding (G.transitionFinsupp f)) : G.transitionOperator = T := by
  apply LinearMap.extendOfNorm_unique G.finiteEmbedding_denseRange 1
    (fun f ↦ by simpa using G.norm_finiteEmbedding_transitionFinsupp_le f)
  apply LinearMap.ext
  intro f
  exact hT f

/-- Decoded values of the extension satisfy the original finite-row transition formula. -/
theorem value_transitionOperator (u : G.Hilbert) (x : V) :
    G.value (G.transitionOperator u) x = G.transitionAction (G.value u) x := by
  classical
  refine G.finiteEmbedding_denseRange.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact (G.continuous_value x).comp G.transitionOperator.continuous
  · unfold transitionAction
    exact continuous_finsetSum _ (fun y _ ↦ continuous_const.mul (G.continuous_value y))
  · intro f
    simp only [G.transitionOperator_finiteEmbedding, G.value_finiteEmbedding,
      G.transitionFinsupp_apply]
    congr 1
    funext y
    exact (G.value_finiteEmbedding f y).symm

/-- Every transition row against physical values is summable, because its support is finite. -/
theorem summable_transition_value (u : G.Hilbert) (x : V) :
    Summable (fun y ↦ (G.transition x y : ℂ) * G.value u y) := by
  apply summable_of_ne_finset_zero (s := G.neighbors x)
  intro y hy
  simp [transition, G.conductance_eq_zero_of_not_mem_neighbors hy]

/-- The manuscript's all-vertex transition sum holds for physical, unscaled values. -/
theorem value_transitionOperator_eq_tsum (u : G.Hilbert) (x : V) :
    G.value (G.transitionOperator u) x =
      ∑' y, (G.transition x y : ℂ) * G.value u y := by
  classical
  rw [G.value_transitionOperator, transitionAction]
  symm
  apply tsum_eq_sum
  intro y hy
  simp [transition, G.conductance_eq_zero_of_not_mem_neighbors hy]

/-- Reversibility gives Hilbert-space symmetry, first on tests and then by density. -/
theorem transitionOperator_symmetric :
    G.transitionOperator.toLinearMap.IsSymmetric := by
  intro u v
  refine G.finiteEmbedding_denseRange.induction_on₂
    (p := fun u v ↦ inner ℂ (G.transitionOperator u) v = inner ℂ u (G.transitionOperator v))
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u v
  intro f g
  rw [G.transitionOperator_finiteEmbedding, G.transitionOperator_finiteEmbedding,
    G.inner_finiteEmbedding_finiteEmbedding, G.inner_finiteEmbedding_finiteEmbedding]
  exact G.weightedInner_transitionFinsupp f g

/-- The bounded normalized transition is self-adjoint on the full weighted Hilbert space. -/
theorem transitionOperator_selfAdjoint : IsSelfAdjoint G.transitionOperator :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr G.transitionOperator_symmetric

/-- The manuscript's normalized generator `Δ = P - I`, with domain the entire Hilbert space. -/
def laplacianOperator : G.Hilbert →L[ℂ] G.Hilbert :=
  G.transitionOperator - ContinuousLinearMap.id ℂ G.Hilbert

/-- The Hilbert generator agrees with the unchanged finite-support generator. -/
@[simp] theorem laplacianOperator_finiteEmbedding (f : V →₀ ℂ) :
    G.laplacianOperator (G.finiteEmbedding f) = G.finiteEmbedding (G.laplacianFinsupp f) := by
  rw [G.laplacianFinsupp_eq_transitionFinsupp_sub, map_sub]
  exact congrArg (fun u ↦ u - G.finiteEmbedding f) (G.transitionOperator_finiteEmbedding f)

/-- The Hilbert generator has the original locally finite generator at every physical vertex. -/
theorem value_laplacianOperator (u : G.Hilbert) (x : V) :
    G.value (G.laplacianOperator u) x = G.laplacian (G.value u) x := by
  rw [G.laplacian_eq_transitionAction_sub]
  rw [← G.pointEvaluation_apply, laplacianOperator,
    sub_apply, ContinuousLinearMap.id_apply]
  rw [map_sub, G.pointEvaluation_apply, G.pointEvaluation_apply, G.value_transitionOperator]

/-- A pointwise bound for the normalized generator. -/
theorem norm_laplacianOperator_apply_le (u : G.Hilbert) :
    ‖G.laplacianOperator u‖ ≤ 2 * ‖u‖ := by
  change ‖G.transitionOperator u - u‖ ≤ _
  calc
    _ ≤ ‖G.transitionOperator u‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ 2 * ‖u‖ := by linarith [G.norm_transitionOperator_apply_le u]

/-- The generator has operator norm at most two without mass bounds. -/
theorem norm_laplacianOperator_le : ‖G.laplacianOperator‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) G.norm_laplacianOperator_apply_le

/-- The normalized generator is self-adjoint on the whole space. -/
theorem laplacianOperator_selfAdjoint : IsSelfAdjoint G.laplacianOperator := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  exact G.transitionOperator_symmetric.sub LinearMap.IsSymmetric.id

end

end PAM.LocallyFiniteGraph.WeightedGraph
