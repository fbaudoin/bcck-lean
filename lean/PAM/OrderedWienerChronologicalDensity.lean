module

public import PAM.OrderedWienerSorting
public import PAM.OrderedWienerDensityTransfer
public import PAM.OrderedWienerMeshCollision

/-!
# Chronological coordinate rectangles are dense in the symmetric Hilbert power

Exact uniform-mesh subdivision splits a coordinate tensor into distinct-cell
terms and collision terms. Sorting puts every distinct-cell symmetrization in
the chronological rectangle space; the proved collision estimate makes the
remaining norm arbitrarily small. First-domain coordinate density then handles
arbitrary deterministic symmetric tensors. The positive-order statement avoids
introducing a global nonempty-vertex assumption for order zero.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped NNReal BigOperators Topology

noncomputable section

namespace PAM.OrderedWienerChronologicalDensity

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact separation of a finite tensor expansion into distinct-cell and
repeated-cell terms, with the literal bounded symmetrization operator. -/
theorem sym_sum_split {n m : ℕ} (x : Fin n → Fin m → H) :
    OrderedWienerTensor.sym H (fun i ↦ ∑ j, x i j) =
      OrderedWienerTensor.average H n
        (∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ Function.Injective k),
          OrderedWienerTensor.pureHilbert H (fun i ↦ x i (k i))) +
      OrderedWienerTensor.average H n
        (∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ ¬ Function.Injective k),
          OrderedWienerTensor.pureHilbert H (fun i ↦ x i (k i))) := by
  classical
  rw [← OrderedWienerTensor.average_pureHilbert, OrderedWienerTensor.pureHilbert_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective,
    map_add]

section Rectangles

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Reversed or degenerate interval cutoffs are their original covariance-null zero class. -/
theorem cutoff_eq_zero_of_le (a b : ℝ≥0) (hba : b ≤ a) (y : V) :
    OrderedWienerFirst.cutoff G N a b y = 0 := by
  unfold OrderedWienerFirst.cutoff
  simp only [Ioc_eq_empty (not_lt_of_ge hba), indicatorConstLp_empty]

/-- Normalizing a reversed left endpoint changes no deterministic cutoff class. -/
theorem cutoff_min_left (a b : ℝ≥0) (y : V) :
    OrderedWienerFirst.cutoff G N (min a b) b y = OrderedWienerFirst.cutoff G N a b y := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
  · rw [min_eq_right (le_of_not_ge hab), cutoff_eq_zero_of_le G N b b le_rfl,
      cutoff_eq_zero_of_le G N a b (le_of_not_ge hab)]

/-- Every positive-order symmetric coordinate tensor belongs to any closed
linear space containing all chronological coordinate rectangles. -/
theorem sym_cutoffs_mem_of_rectangles {n : ℕ} (hn : 0 < n)
    (S : Submodule ℝ (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n))
    (hS : IsClosed (S : Set (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n)))
    (hrect : ∀ r, OrderedWienerIntegral.rectangle G N n r ∈ S)
    (a b : Fin n → ℝ≥0) (y : Fin n → V) :
    OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
      (fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i)) ∈ S := by
  classical
  let A : Fin n → ℝ≥0 := fun i ↦ min (a i) (b i)
  let T : ℝ≥0 := ∑ i, b i
  have hab (i : Fin n) : A i ≤ b i := min_le_right _ _
  have hb (i : Fin n) : b i ≤ T :=
    Finset.single_le_sum (fun j _ ↦ bot_le) (Finset.mem_univ i)
  have heq : (fun i ↦ OrderedWienerFirst.cutoff G N (A i) (b i) (y i)) =
      (fun i ↦ OrderedWienerFirst.cutoff G N (a i) (b i) (y i)) := by
    funext i
    exact cutoff_min_left G N (a i) (b i) (y i)
  rw [← heq]
  apply (Metric.mem_of_closed' hS).mpr
  intro ε hε
  let Q := OrderedWienerTensor.average (OrderedWienerFirst.Domain G N) n
  obtain ⟨m, hm, hsmall⟩ := OrderedWienerMeshCollision.exists_small_collision
    G N hn T A b hab y (ε / (‖Q‖ + 1)) (by positivity)
  let x : Fin n → Fin m → OrderedWienerFirst.Domain G N :=
    fun i j ↦ OrderedWienerMesh.row G N T m (A i) (b i) (y i) j
  let good := Q (∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin m ↦ Function.Injective k),
    OrderedWienerTensor.pureHilbert (OrderedWienerFirst.Domain G N) (fun i ↦ x i (k i)))
  have hgood : good ∈ S := by
    unfold good
    rw [map_sum]
    apply S.sum_mem
    intro k hk
    rw [OrderedWienerTensor.average_pureHilbert]
    exact OrderedWienerSorting.sym_cutoff_cells_mem G N hn S hrect
      (OrderedWienerMesh.grid T m) (OrderedWienerMesh.monotone_grid T m)
      (fun i j ↦ OrderedWienerMesh.clamp (OrderedWienerMesh.grid T m j)
        (OrderedWienerMesh.grid T m (j.val + 1)) (A i))
      (fun i j ↦ OrderedWienerMesh.clamp (OrderedWienerMesh.grid T m j)
        (OrderedWienerMesh.grid T m (j.val + 1)) (b i)) y
      (fun i j ↦ OrderedWienerMesh.clamp_mono _ _ (hab i))
      (fun i j ↦ OrderedWienerMesh.le_clamp _ _ _)
      (fun i j ↦ OrderedWienerMesh.clamp_le _ _ _
        (OrderedWienerMesh.monotone_grid T m (Nat.le_succ j.val)))
      k (Finset.mem_filter.mp hk).2
  refine ⟨good, hgood, ?_⟩
  have hsplit : OrderedWienerTensor.sym (OrderedWienerFirst.Domain G N)
      (fun i ↦ OrderedWienerFirst.cutoff G N (A i) (b i) (y i)) =
        good + Q (OrderedWienerMeshCollision.collision G N T m A b y) := by
    have hs := sym_sum_split (OrderedWienerFirst.Domain G N) x
    have hx (i : Fin n) : (∑ j, x i j) =
        OrderedWienerFirst.cutoff G N (A i) (b i) (y i) :=
      OrderedWienerMesh.sum_row G N T m hm (A i) (b i) (hab i) (hb i) (y i)
    simpa only [hx, good, Q, OrderedWienerMeshCollision.collision, x] using hs
  rw [dist_eq_norm, hsplit, add_sub_cancel_left]
  calc
    _ ≤ ‖Q‖ * ‖OrderedWienerMeshCollision.collision G N T m A b y‖ := Q.le_opNorm _
    _ ≤ (‖Q‖ + 1) * ‖OrderedWienerMeshCollision.collision G N T m A b y‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖Q‖ + 1) * (ε / (‖Q‖ + 1)) :=
      mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Positive-order chronological coordinate rectangles are dense in the whole
standard symmetric Hilbert tensor power, in its unchanged covariance tensor norm. -/
theorem mem_symmetric_of_rectangles {n : ℕ} (hn : 0 < n)
    (S : Submodule ℝ (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n))
    (hS : IsClosed (S : Set (OrderedWienerTensor.HilbertPower (OrderedWienerFirst.Domain G N) n)))
    (hrect : ∀ r, OrderedWienerIntegral.rectangle G N n r ∈ S)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) : h.val ∈ S :=
  OrderedWienerDensityTransfer.mem_symmetric_of_cutoff_tuples G N S hS
    (sym_cutoffs_mem_of_rectangles G N hn S hS hrect) h

/-- The chronological symmetric rectangle span has exactly the standard symmetric
Hilbert power as its norm closure. -/
theorem closure_span_rectangles {n : ℕ} (hn : 0 < n) :
    (Submodule.span ℝ (Set.range (OrderedWienerIntegral.rectangle G N n))).topologicalClosure =
      OrderedWienerTensor.symmetricSubmodule (OrderedWienerFirst.Domain G N) n := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨r, rfl⟩
      exact OrderedWienerTensor.sym_mem _ _
    · exact OrderedWienerTensor.isClosed_symmetricSubmodule _ _
  · intro h hh
    exact mem_symmetric_of_rectangles G N hn _ (Submodule.isClosed_topologicalClosure _)
      (fun r ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self r)))
      ⟨h, hh⟩

/-- Every positive-order standard symmetric tensor has an actual preimage in
the original deterministic ordered-rectangle completion. -/
theorem exists_ordered_preimage {n : ℕ} (hn : 0 < n)
    (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
    ∃ k : OrderedWienerCompletion.Domain G N n, OrderedWienerIntegral.tensor G N n k = h.val :=
  mem_symmetric_of_rectangles G N hn _ (OrderedWienerDensityTransfer.isClosed_range_tensor G N n)
    (OrderedWienerDensityTransfer.rectangle_mem_range_tensor G N n) h

end Rectangles

end PAM.OrderedWienerChronologicalDensity
