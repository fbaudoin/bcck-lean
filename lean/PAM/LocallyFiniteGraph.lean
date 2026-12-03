module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators

/-!
# Locally finite weighted graphs and finite-support functions

Conductances have finite row support, including any loop. Vertex masses use the full original
row sum. No finite induced graph or boundary renormalization is used. The algebraic definitions
work on arbitrary vertex types; in particular, they apply to the manuscript's countable graphs.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace PAM.LocallyFiniteGraph

/-- A row-finite weighted graph with symmetric nonnegative conductances and positive masses. -/
structure WeightedGraph (V : Type*) where
  conductance : V → V →₀ ℝ
  symmetric : ∀ x y, conductance x y = conductance y x
  nonneg : ∀ x y, 0 ≤ conductance x y
  mass_pos : ∀ x, 0 < (conductance x).sum (fun _ a ↦ a)

namespace WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The finite nonzero conductance support of a row, including its loop if present. -/
def neighbors (x : V) : Finset V := (G.conductance x).support

/-- The original full row mass; no mass is discarded at a support boundary. -/
def mass (x : V) : ℝ := (G.conductance x).sum (fun _ a ↦ a)

/-- The manuscript's normalized transition coefficient. -/
def transition (x y : V) : ℝ := G.conductance x y / G.mass x

/-- The normalized generator, defined pointwise for every complex-valued function. -/
def laplacian (f : V → ℂ) (x : V) : ℂ :=
  ∑ y ∈ G.neighbors x, (G.transition x y : ℂ) * (f y - f x)

/-- A finite set together with every vertex incident to its nonzero conductances. -/
def halo (s : Finset V) : Finset V := by
  classical
  exact s ∪ s.biUnion G.neighbors

/-- The original weighted pairing against a finitely supported second argument. -/
def weightedInner (u : V → ℂ) (f : V →₀ ℂ) : ℂ :=
  f.sum (fun x fx ↦ (G.mass x : ℂ) * conj (u x) * fx)

/-- Membership in the neighbor set means precisely a nonzero conductance. -/
@[simp] theorem mem_neighbors (x y : V) : y ∈ G.neighbors x ↔ G.conductance x y ≠ 0 :=
  Finsupp.mem_support_iff

/-- A conductance vanishes outside its original finite row support. -/
theorem conductance_eq_zero_of_not_mem_neighbors {x y : V} (hy : y ∉ G.neighbors x) :
    G.conductance x y = 0 := by
  simpa only [G.mem_neighbors, not_not] using hy

/-- Every vertex in a finite set belongs to its halo. -/
theorem subset_halo (s : Finset V) : s ⊆ G.halo s := by
  classical
  exact Finset.subset_union_left

/-- Every neighbor of a vertex in the original finite set belongs to its halo. -/
theorem neighbors_subset_halo {s : Finset V} {x : V} (hx : x ∈ s) :
    G.neighbors x ⊆ G.halo s := by
  classical
  intro y hy
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)

/-- Multiplying a normalized coefficient by its original row mass gives the conductance. -/
theorem mass_mul_transition (x y : V) : G.mass x * G.transition x y = G.conductance x y := by
  exact mul_div_cancel₀ _ (ne_of_gt (G.mass_pos x))

/-- The row mass is the full finite-support sum over all vertices. -/
theorem mass_eq_finsum (x : V) : G.mass x = ∑ᶠ y, G.conductance x y := by
  classical
  change (∑ y ∈ (G.conductance x).support, G.conductance x y) = _
  symm
  apply finsum_eq_sum_of_support_subset
  intro y hy
  exact Finsupp.mem_support_iff.mpr hy

/-- Every original normalized transition coefficient is nonnegative. -/
theorem transition_nonneg (x y : V) : 0 ≤ G.transition x y := by
  exact div_nonneg (G.nonneg x y) (G.mass_pos x).le

/-- Every original normalized row has total transition mass one. -/
theorem sum_transition (x : V) : (∑ y ∈ G.neighbors x, G.transition x y) = 1 := by
  simp only [transition, div_eq_mul_inv, ← Finset.sum_mul]
  change G.mass x * (G.mass x)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (G.mass_pos x))

/-- The normalized complex generator has the original conductance numerator. -/
theorem mass_mul_laplacian (f : V → ℂ) (x : V) :
    (G.mass x : ℂ) * G.laplacian f x =
      ∑ y ∈ G.neighbors x, (G.conductance x y : ℂ) * (f y - f x) := by
  simp only [laplacian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← mul_assoc, ← Complex.ofReal_mul, G.mass_mul_transition]

/-- A pairing can be computed over any finite set containing the test support. -/
theorem weightedInner_eq_sum (u : V → ℂ) (f : V →₀ ℂ) (s : Finset V)
    (hs : f.support ⊆ s) :
    G.weightedInner u f = ∑ x ∈ s, (G.mass x : ℂ) * conj (u x) * f x := by
  exact Finsupp.sum_of_support_subset f hs _ (by intro x _; simp)

/-- A finite-support generator can be summed over the common halo without changing any mass. -/
theorem laplacian_eq_sum_halo (f : V →₀ ℂ) (x : V) :
    G.laplacian f x =
      ∑ y ∈ G.halo f.support, (G.transition x y : ℂ) * (f y - f x) := by
  classical
  unfold laplacian
  apply Finset.sum_congr_of_eq_on_inter
  · intro y hy hyn
    have hfy : f y = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hyn (G.subset_halo _ h)
    have hfx : f x = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hxs
      exact hyn (G.neighbors_subset_halo hxs hy)
    simp [hfx, hfy]
  · intro y _ hyn
    have hc := G.conductance_eq_zero_of_not_mem_neighbors hyn
    simp [transition, hc]
  · intro y _ _
    rfl

/-- The generator of a finite-support function vanishes outside its finite incident halo. -/
theorem laplacian_eq_zero_of_not_mem_halo (f : V →₀ ℂ) {x : V}
    (hx : x ∉ G.halo f.support) : G.laplacian f x = 0 := by
  classical
  have hfx : f x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (G.subset_halo _ h)
  unfold laplacian
  apply Finset.sum_eq_zero
  intro y hy
  have hfy : f y = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hys
    have hyx : x ∈ G.neighbors y := by
      rw [G.mem_neighbors, ← G.symmetric x y]
      exact (G.mem_neighbors x y).mp hy
    exact hx (G.neighbors_subset_halo hys hyx)
  simp [hfx, hfy]

/-- The pointwise generator, packaged as a finitely supported complex function. -/
def laplacianFinsupp (f : V →₀ ℂ) : V →₀ ℂ := by
  classical
  exact Finsupp.onFinset (G.halo f.support) (G.laplacian f) (fun x hx ↦ by
    by_contra h
    exact hx (G.laplacian_eq_zero_of_not_mem_halo f h))

/-- Packaging the generator as a finite-support function does not change any value. -/
@[simp] theorem laplacianFinsupp_apply (f : V →₀ ℂ) (x : V) :
    G.laplacianFinsupp f x = G.laplacian f x := by
  classical
  exact Finsupp.onFinset_apply

/-- The generator's support is contained in the test support and its incident neighbors. -/
theorem support_laplacianFinsupp_subset_halo (f : V →₀ ℂ) :
    (G.laplacianFinsupp f).support ⊆ G.halo f.support := by
  classical
  exact Finsupp.support_onFinset_subset

end

end WeightedGraph

end PAM.LocallyFiniteGraph
