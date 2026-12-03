module

public import PAM.BoundedHeatOperator

/-!
# The original normalized generator on bounded physical functions

The existing supremum-norm space stores physical values directly. Original finite
transition rows define a contraction, and their difference from the identity is the
original physical graph Laplacian. Compatibility uses decoded Hilbert values.
-/

@[expose] public section

open scoped BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Every original transition row contracts the supremum norm of bounded physical values. -/
theorem norm_transitionAction_bounded_le (f : G.Bounded) (x : V) :
    ‖G.transitionAction f x‖ ≤ ‖f‖ := by
  classical
  calc
    ‖G.transitionAction f x‖ ≤ ∑ y ∈ G.neighbors x, G.transition x y * ‖f y‖ := by
      simpa only [transitionAction, norm_mul,
        Complex.norm_of_nonneg (G.transition_nonneg x _)] using
        norm_sum_le (G.neighbors x) (fun y ↦ (G.transition x y : ℂ) * f y)
    _ ≤ ∑ y ∈ G.neighbors x, G.transition x y * ‖f‖ :=
      Finset.sum_le_sum (fun y _ ↦ mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm ENNReal.top_ne_zero f y) (G.transition_nonneg x y))
    _ = ‖f‖ := by rw [← Finset.sum_mul, G.sum_transition, one_mul]

/-- The original physical transition rows as a complex linear map on bounded functions. -/
def boundedTransitionLinear : G.Bounded →ₗ[ℂ] G.Bounded where
  toFun f := ⟨G.transitionAction f, by
    apply memℓp_infty
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact G.norm_transitionAction_bounded_le f x⟩
  map_add' f g := by
    apply lp.ext
    funext x
    change G.transitionAction (f + g) x = G.transitionAction f x + G.transitionAction g x
    simp [transitionAction, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    apply lp.ext
    funext x
    change G.transitionAction (c • f) x = c * G.transitionAction f x
    simp only [transitionAction, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

private theorem norm_boundedTransitionLinear_le (f : G.Bounded) :
    ‖G.boundedTransitionLinear f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg f)
  exact G.norm_transitionAction_bounded_le f

/-- The normalized transition on the existing bounded physical space. -/
def boundedTransitionOperator : G.Bounded →L[ℂ] G.Bounded :=
  G.boundedTransitionLinear.mkContinuous 1 (fun f ↦ by
    simpa only [one_mul] using G.norm_boundedTransitionLinear_le f)

/-- The bounded transition uses exactly the original finite physical transition rows. -/
@[simp] theorem boundedTransitionOperator_apply (f : G.Bounded) (x : V) :
    G.boundedTransitionOperator f x = G.transitionAction f x := rfl

/-- The bounded transition contracts the supremum norm. -/
theorem norm_boundedTransitionOperator_apply_le (f : G.Bounded) :
    ‖G.boundedTransitionOperator f‖ ≤ ‖f‖ := G.norm_boundedTransitionLinear_le f

/-- The bounded transition has operator norm at most one, including empty vertex types. -/
theorem norm_boundedTransitionOperator_le : ‖G.boundedTransitionOperator‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using G.norm_boundedTransitionOperator_apply_le f

/-- The original normalized graph generator on all bounded physical functions. -/
def boundedLaplacianOperator : G.Bounded →L[ℂ] G.Bounded :=
  G.boundedTransitionOperator - ContinuousLinearMap.id ℂ G.Bounded

/-- At every physical vertex the bounded generator is the original graph Laplacian. -/
@[simp] theorem boundedLaplacianOperator_apply (f : G.Bounded) (x : V) :
    G.boundedLaplacianOperator f x = G.laplacian f x := by
  change G.transitionAction f x - f x = _
  exact (G.laplacian_eq_transitionAction_sub f x).symm

/-- The bounded generator satisfies the supremum-norm estimate with constant two. -/
theorem norm_boundedLaplacianOperator_apply_le (f : G.Bounded) :
    ‖G.boundedLaplacianOperator f‖ ≤ 2 * ‖f‖ := by
  change ‖G.boundedTransitionOperator f - f‖ ≤ _
  calc
    _ ≤ ‖G.boundedTransitionOperator f‖ + ‖f‖ := norm_sub_le _ _
    _ ≤ 2 * ‖f‖ := by linarith [G.norm_boundedTransitionOperator_apply_le f]

/-- The original bounded physical generator has operator norm at most two. -/
theorem norm_boundedLaplacianOperator_le : ‖G.boundedLaplacianOperator‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    G.norm_boundedLaplacianOperator_apply_le

/-- On the common physical domain the two normalized transitions agree. -/
theorem boundedTransitionOperator_eq_hilbert (f : G.Bounded) (u : G.Hilbert)
    (hf : ∀ y, f y = G.value u y) (x : V) :
    G.boundedTransitionOperator f x = G.value (G.transitionOperator u) x := by
  rw [G.boundedTransitionOperator_apply, G.value_transitionOperator]
  congr 1
  funext y
  exact hf y

/-- The bounded and Hilbert generators agree on their common physical domain. -/
theorem boundedLaplacianOperator_eq_hilbert (f : G.Bounded) (u : G.Hilbert)
    (hf : ∀ y, f y = G.value u y) (x : V) :
    G.boundedLaplacianOperator f x = G.value (G.laplacianOperator u) x := by
  rw [G.boundedLaplacianOperator_apply, G.value_laplacianOperator]
  congr 1
  funext y
  exact hf y

end

end PAM.LocallyFiniteGraph.WeightedGraph
