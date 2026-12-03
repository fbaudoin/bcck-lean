module

public import PAM.LocallyFiniteGraph
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# The original transition action on finite-support physical functions

Rows include loops and retain the full original conductances and vertex masses. The action
has finite support in the incident halo and is symmetric for the original weighted pairing.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The normalized transition formula on physical vertex functions. -/
def transitionAction (f : V → ℂ) (x : V) : ℂ :=
  ∑ y ∈ G.neighbors x, (G.transition x y : ℂ) * f y

/-- The transition formula is also the global sum; all terms outside the row vanish. -/
theorem transitionAction_eq_tsum (f : V → ℂ) (x : V) :
    G.transitionAction f x = ∑' y, (G.transition x y : ℂ) * f y := by
  classical
  symm
  apply tsum_eq_sum
  intro y hy
  simp [transition, G.conductance_eq_zero_of_not_mem_neighbors hy]

/-- Detailed balance uses the full original masses and symmetric conductances. -/
theorem transition_reversible (x y : V) :
    G.mass x * G.transition x y = G.mass y * G.transition y x := by
  rw [G.mass_mul_transition, G.mass_mul_transition, G.symmetric]

/-- The existing normalized generator is the transition action minus the identity. -/
theorem laplacian_eq_transitionAction_sub (f : V → ℂ) (x : V) :
    G.laplacian f x = G.transitionAction f x - f x := by
  simp only [laplacian, transitionAction, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Complex.ofReal_sum, G.sum_transition, Complex.ofReal_one, one_mul]

/-- The transition numerator is the original conductance row sum. -/
theorem mass_mul_transitionAction (f : V → ℂ) (x : V) :
    (G.mass x : ℂ) * G.transitionAction f x =
      ∑ y ∈ G.neighbors x, (G.conductance x y : ℂ) * f y := by
  simp only [transitionAction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, ← Complex.ofReal_mul, G.mass_mul_transition]

/-- A finite-support transition sum may be evaluated on any superset of its input support. -/
theorem transitionAction_eq_sum (f : V →₀ ℂ) (x : V) (s : Finset V)
    (hs : f.support ⊆ s) :
    G.transitionAction f x = ∑ y ∈ s, (G.transition x y : ℂ) * f y := by
  classical
  unfold transitionAction
  apply Finset.sum_congr_of_eq_on_inter
  · intro y _ hy
    simp [Finsupp.notMem_support_iff.mp (fun h ↦ hy (hs h))]
  · intro y _ hy
    simp [transition, G.conductance_eq_zero_of_not_mem_neighbors hy]
  · intro y _ _
    rfl

/-- The transition of a finite-support function vanishes outside its incident halo. -/
theorem transitionAction_eq_zero_of_not_mem_halo (f : V →₀ ℂ) {x : V}
    (hx : x ∉ G.halo f.support) : G.transitionAction f x = 0 := by
  have hfx : f x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (G.subset_halo _ h)
  have h := G.laplacian_eq_zero_of_not_mem_halo f hx
  rw [G.laplacian_eq_transitionAction_sub, hfx, sub_zero] at h
  exact h

/-- The transition action, packaged as a complex linear map of finite-support functions. -/
def transitionFinsupp : (V →₀ ℂ) →ₗ[ℂ] (V →₀ ℂ) where
  toFun f := by
    classical
    exact Finsupp.onFinset (G.halo f.support) (G.transitionAction f) (fun x hx ↦ by
      by_contra h
      exact hx (G.transitionAction_eq_zero_of_not_mem_halo f h))
  map_add' f g := by
    ext x
    change G.transitionAction (f + g) x = G.transitionAction f x + G.transitionAction g x
    simp [transitionAction, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    ext x
    change G.transitionAction (a • f) x = a * G.transitionAction f x
    simp only [transitionAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring

/-- The finite-support transition map has exactly the physical transition values. -/
@[simp] theorem transitionFinsupp_apply (f : V →₀ ℂ) (x : V) :
    G.transitionFinsupp f x = G.transitionAction f x := by
  rfl

/-- The output support retains every original boundary contribution in the incident halo. -/
theorem support_transitionFinsupp_subset_halo (f : V →₀ ℂ) :
    (G.transitionFinsupp f).support ⊆ G.halo f.support := by
  intro x hx
  by_contra h
  exact Finsupp.mem_support_iff.mp hx (by
    rw [G.transitionFinsupp_apply]
    exact G.transitionAction_eq_zero_of_not_mem_halo f h)

/-- The existing finite-support generator is precisely transition minus identity. -/
theorem laplacianFinsupp_eq_transitionFinsupp_sub (f : V →₀ ℂ) :
    G.laplacianFinsupp f = G.transitionFinsupp f - f := by
  ext x
  simp only [laplacianFinsupp_apply, Finsupp.sub_apply, transitionFinsupp_apply,
    G.laplacian_eq_transitionAction_sub]

private theorem weightedInner_transition_eq_double_sum (f g : V →₀ ℂ) :
    G.weightedInner (G.transitionFinsupp f) g =
      ∑ x ∈ g.support, ∑ y ∈ f.support,
        (G.conductance x y : ℂ) * conj (f y) * g x := by
  classical
  rw [G.weightedInner_eq_sum _ _ _ (Finset.Subset.refl _)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [G.transitionFinsupp_apply, G.transitionAction_eq_sum f x f.support
    (Finset.Subset.refl _)]
  simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, ← Complex.ofReal_mul, G.mass_mul_transition]

/-- Reversibility gives symmetry on finite-support physical functions in the original pairing. -/
theorem weightedInner_transitionFinsupp (f g : V →₀ ℂ) :
    G.weightedInner (G.transitionFinsupp f) g =
      G.weightedInner f (G.transitionFinsupp g) := by
  classical
  rw [G.weightedInner_transition_eq_double_sum]
  have hconj : ∀ (u : V →₀ ℂ) (v : V →₀ ℂ),
      conj (G.weightedInner u v) = G.weightedInner v u := by
    intro u v
    let s := u.support ∪ v.support
    rw [G.weightedInner_eq_sum u v s Finset.subset_union_right,
      G.weightedInner_eq_sum v u s Finset.subset_union_left, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  rw [← hconj (G.transitionFinsupp g) f, G.weightedInner_transition_eq_double_sum,
    map_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  rw [G.symmetric]
  ring

end

end PAM.LocallyFiniteGraph.WeightedGraph
