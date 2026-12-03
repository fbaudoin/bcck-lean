module
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Separation.Regular

/-! # Countably many relatively compact boxes detect pairs of distinct points -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section

namespace BCCK.CountableJumpNeighborhoods

variable (X : Type*) [TopologicalSpace X]

/-- Two open test sets with compact closures inside disjoint open supports. -/
structure Box where
  left : Set X
  right : Set X
  left_open : IsOpen left
  right_open : IsOpen right
  left_neighborhood : Set X
  right_neighborhood : Set X
  left_neighborhood_open : IsOpen left_neighborhood
  right_neighborhood_open : IsOpen right_neighborhood
  left_compact : IsCompact (closure left)
  right_compact : IsCompact (closure right)
  left_subset : closure left ⊆ left_neighborhood
  right_subset : closure right ⊆ right_neighborhood
  disjoint_neighborhoods : Disjoint left_neighborhood right_neighborhood

variable [LocallyCompactSpace X] [T25Space X]

private theorem exists_box {x y : X} (hxy : x ≠ y) :
    ∃ b : Box X, x ∈ b.left ∧ y ∈ b.right := by
  obtain ⟨U, hxU, hU, V, hyV, hV, hUV⟩ := exists_open_nhds_disjoint_closure hxy
  obtain ⟨A, hA, hxA, hAU, hAc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.mpr hxU)
  obtain ⟨B, hB, hyB, hBV, hBc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := y)) hV (singleton_subset_iff.mpr hyV)
  exact ⟨⟨A, B, hA, hB, U, V, hU, hV, hAc, hBc, hAU, hBV,
    hUV.mono subset_closure subset_closure⟩, hxA (mem_singleton _), hyB (mem_singleton _)⟩

/-- The actual ordered pairs off the diagonal have a countable cover by such boxes. -/
theorem exists_countable_boxes [SecondCountableTopology X] :
    ∃ J : Set (Box X), J.Countable ∧ ∀ x y : X, x ≠ y →
      ∃ b : J, b.val.left ∈ 𝓝 x ∧ b.val.right ∈ 𝓝 y := by
  let S : Set (X × X) := {q | q.1 ≠ q.2}
  let F : Box X → Set (X × X) := fun b ↦ b.left ×ˢ b.right
  have hS : S ⊆ ⋃ b, F b := by
    intro q hq
    obtain ⟨b, h₁, h₂⟩ := exists_box X hq
    exact mem_iUnion.mpr ⟨b, h₁, h₂⟩
  obtain ⟨J, hJ, hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    F (fun b ↦ b.left_open.prod b.right_open) hS
  refine ⟨J, hJ, ?_⟩
  intro x y hxy
  obtain ⟨b, hbJ, hb⟩ := mem_iUnion₂.mp (hcov (show (x,y) ∈ S from hxy))
  exact ⟨⟨b, hbJ⟩, b.left_open.mem_nhds hb.1, b.right_open.mem_nhds hb.2⟩

end BCCK.CountableJumpNeighborhoods
