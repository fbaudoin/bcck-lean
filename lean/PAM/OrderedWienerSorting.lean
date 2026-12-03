module

public import PAM.OrderedWienerIntegral
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorting chronological coordinate tensor rectangles

Permutation invariance of the literal symmetric tensor allows an injective
selection of mesh cells to be sorted into the actual chronological rectangle
space. Finite chronological data are extended only after positive order supplies
a site; no global nonemptiness assumption is imposed on the vertex type.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.OrderedWienerSorting

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The literal `1/n!` average is invariant under every reindexing of its slots. -/
theorem sym_comp_perm {n : ℕ} (h : Fin n → H) (p : Equiv.Perm (Fin n)) :
    OrderedWienerTensor.sym H (h ∘ p) = OrderedWienerTensor.sym H h := by
  unfold OrderedWienerTensor.sym
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p)
    (fun q : Equiv.Perm (Fin n) ↦ OrderedWienerTensor.pureHilbert H (h ∘ q))

/-- An injective tuple can be sorted without changing its symmetric tensor. -/
theorem sym_sort {n m : ℕ} (x : Fin n → Fin m → H) (k : Fin n → Fin m) :
    OrderedWienerTensor.sym H (fun i ↦ x i (k i)) =
      OrderedWienerTensor.sym H
        (fun i ↦ x (Tuple.sort k i) (k (Tuple.sort k i))) :=
  (sym_comp_perm H (fun i ↦ x i (k i)) (Tuple.sort k)).symm

/-- Sorting an injective selection makes its cell numbers strictly increasing. -/
theorem strictMono_sorted {n m : ℕ} (k : Fin n → Fin m) (hk : Function.Injective k) :
    StrictMono (k ∘ Tuple.sort k) :=
  (Tuple.monotone_sort k).strictMono_of_injective (hk.comp (Tuple.sort k).injective)

section Rectangles

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Positive-order finite chronological data extend to the original infinite
presentation type by a degenerate tail at the horizon. -/
def finiteRectangle {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ≥0) (y : Fin n → V)
    (T : ℝ≥0) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ T)
    (hsep : ∀ i j, i < j → b i ≤ a j) : OrderedWienerCompletion.Rectangle V where
  left i := if hi : i < n then a ⟨i, hi⟩ else T
  right i := if hi : i < n then b ⟨i, hi⟩ else T
  site i := if hi : i < n then y ⟨i, hi⟩ else y ⟨0, hn⟩
  ordered i := by
    split_ifs with hi
    · exact hab ⟨i, hi⟩
    · exact le_rfl
  separated i j hij := by
    by_cases hi : i < n <;> by_cases hj : j < n
    · simp only [dite_eq_left hi, dite_eq_left hj]
      exact hsep ⟨i, hi⟩ ⟨j, hj⟩ hij
    · simp only [dite_eq_left hi, dite_eq_right hj]
      exact hb ⟨i, hi⟩
    · exact False.elim (hi (hij.trans hj))
    · simp only [dite_eq_right hi, dite_eq_right hj]
      exact le_rfl

omit [μ.IsComplete] in
/-- Extending the unused tail does not alter the actual finite symmetric tensor. -/
theorem rectangle_finiteRectangle {n : ℕ} (hn : 0 < n)
    (a b : Fin n → ℝ≥0) (y : Fin n → V) (T : ℝ≥0)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ T)
    (hsep : ∀ i j, i < j → b i ≤ a j) :
    OrderedWienerIntegral.rectangle G N n (finiteRectangle hn a b y T hab hb hsep) =
      OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
        (fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i)) := by
  unfold OrderedWienerIntegral.rectangle
  congr 1
  funext i
  simp only [finiteRectangle, dite_eq_left i.isLt]

omit [μ.IsComplete] in
/-- Distinct mesh cells sort into one actual chronological rectangle tensor.
Endpoints may be clipped separately in each row, and zero-length slots remain valid. -/
theorem exists_rectangle_of_injective_cells {n m : ℕ} (hn : 0 < n)
    (t : ℕ → ℝ≥0) (ht : Monotone t)
    (a b : Fin n → Fin m → ℝ≥0) (y : Fin n → V)
    (hab : ∀ i j, a i j ≤ b i j)
    (ha : ∀ (i : Fin n) (j : Fin m), t j ≤ a i j) (hb : ∀ i j, b i j ≤ t (j.val + 1))
    (k : Fin n → Fin m) (hk : Function.Injective k) :
    ∃ r : OrderedWienerCompletion.Rectangle V,
      OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
        (fun i ↦ OrderedWienerFirst.cutoff G N (a i (k i)) (b i (k i)) (y i)) =
          OrderedWienerIntegral.rectangle G N n r := by
  let p := Tuple.sort k
  let A : Fin n → ℝ≥0 := fun i ↦ a (p i) (k (p i))
  let B : Fin n → ℝ≥0 := fun i ↦ b (p i) (k (p i))
  let Y : Fin n → V := fun i ↦ y (p i)
  have ho (i : Fin n) : A i ≤ B i := hab _ _
  have hT (i : Fin n) : B i ≤ t m :=
    (hb _ _).trans (ht (Nat.succ_le_of_lt (k (p i)).isLt))
  have hs (i j : Fin n) (hij : i < j) : B i ≤ A j := by
    apply (hb _ _).trans
    apply le_trans (ht _ ) (ha _ _)
    exact Nat.succ_le_of_lt (strictMono_sorted k hk hij)
  let r := finiteRectangle hn A B Y (t m) ho hT hs
  refine ⟨r, ?_⟩
  rw [rectangle_finiteRectangle G N hn A B Y (t m) ho hT hs]
  exact sym_sort (OrderedWienerFirst.Domain G N)
    (fun i j ↦ OrderedWienerFirst.cutoff G N (a i j) (b i j) (y i)) k

omit [μ.IsComplete] in
/-- Any linear space containing chronological rectangles contains the
symmetrization of every distinct-cell tuple. -/
theorem sym_cutoff_cells_mem {n m : ℕ} (hn : 0 < n)
    (S : Submodule ℝ (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n))
    (hS : ∀ r, OrderedWienerIntegral.rectangle G N n r ∈ S)
    (t : ℕ → ℝ≥0) (ht : Monotone t)
    (a b : Fin n → Fin m → ℝ≥0) (y : Fin n → V)
    (hab : ∀ i j, a i j ≤ b i j)
    (ha : ∀ (i : Fin n) (j : Fin m), t j ≤ a i j) (hb : ∀ i j, b i j ≤ t (j.val + 1))
    (k : Fin n → Fin m) (hk : Function.Injective k) :
    OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
      (fun i ↦ OrderedWienerFirst.cutoff G N (a i (k i)) (b i (k i)) (y i)) ∈ S := by
  obtain ⟨r, hr⟩ := exists_rectangle_of_injective_cells G N hn t ht a b y hab ha hb k hk
  exact hr ▸ hS r

end Rectangles

end PAM.OrderedWienerSorting
