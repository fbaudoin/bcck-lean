module

public import PAM.GasketFiniteCells
public import PAM.GraphHeatPositive

/-! # The actual unit-conductance infinite pre-Sierpiński gasket

The vertices and edges are the nested union from Barlow §2.9, printed p.76
(chapter PDF p.39), in the triangular coordinates of `GasketFiniteCells`.
Adjacency means a genuine unit cell edge at some finite stage; persistence
identifies this with the source's eventual-edge definition. Original masses
are the full unit-conductance degrees, never recomputed on a finite boundary.
The row bound six below is a proved ambient triangular-lattice bound; it is
not a claim that gasket vertices have degree six. No HKC/volume/resistance
estimate is assumed or proved by this construction.
-/

@[expose] public section
open scoped Classical BigOperators
noncomputable section
namespace PAM.InfiniteGasketGraph
open GasketFiniteCells

def IsVertex (x : Point) : Prop := ∃ n, x ∈ vertices n

abbrev Vertex := {x : Point // IsVertex x}

def origin : Vertex := ⟨0, 0, zero_mem_vertices 0⟩

instance : Nonempty Vertex := ⟨origin⟩

/-- A concrete finite set contains every possible neighbor of a vertex. -/
def candidates (x : Vertex) : Finset Vertex :=
  ((steps.image (fun d ↦ d + x.val)).subtype IsVertex)

theorem adj_mem_candidates (x y : Vertex) (h : Adj x.val y.val) : y ∈ candidates x := by
  apply Finset.mem_subtype.mpr
  exact Finset.mem_image.mpr ⟨y.val - x.val, adj_displacement h, sub_add_cancel _ _⟩

def row (x : Vertex) : Vertex →₀ ℝ :=
  Finsupp.onFinset (candidates x) (fun y ↦ if Adj x.val y.val then 1 else 0)
    (fun y hy ↦ by
      by_cases h : Adj x.val y.val
      · exact adj_mem_candidates x y h
      · exact False.elim (hy (ite_eq_right h)))

@[simp] theorem row_apply (x y : Vertex) :
    row x y = if Adj x.val y.val then 1 else 0 := Finsupp.onFinset_apply

theorem row_nonneg (x y : Vertex) : 0 ≤ row x y := by
  rw [row_apply]
  split_ifs <;> norm_num

theorem row_symmetric (x y : Vertex) : row x y = row y x := by
  simp only [row_apply]
  congr 1
  exact propext ⟨adj_symmetric, adj_symmetric⟩

theorem exists_neighbor (x : Vertex) : ∃ y : Vertex, row x y = 1 := by
  obtain ⟨n, hx⟩ := x.property
  obtain ⟨y, hy, he⟩ := GasketFiniteCells.exists_neighbor hx
  exact ⟨⟨y, n, hy⟩, by simp [row_apply, show Adj x.val y from ⟨n, he⟩]⟩

theorem row_sum_pos (x : Vertex) : 0 < (row x).sum (fun _ a ↦ a) := by
  obtain ⟨y, hy⟩ := exists_neighbor x
  have hm : y ∈ (row x).support := Finsupp.mem_support_iff.mpr (by rw [hy]; norm_num)
  have h := Finset.single_le_sum (s := (row x).support) (f := fun y ↦ row x y)
    (fun y _ ↦ row_nonneg x y) hm
  rw [hy] at h
  exact lt_of_lt_of_le zero_lt_one h

/-- The original conservative normalized graph, with unit conductances on actual cell edges. -/
def graph : LocallyFiniteGraph.WeightedGraph Vertex where
  conductance := row
  symmetric := row_symmetric
  nonneg := row_nonneg
  mass_pos := row_sum_pos

@[simp] theorem conductance (x y : Vertex) :
    graph.conductance x y = if Adj x.val y.val then 1 else 0 := row_apply x y

theorem conductance_pos_iff (x y : Vertex) :
    0 < graph.conductance x y ↔ Adj x.val y.val := by
  rw [conductance]
  split_ifs <;> simp_all

/-- The source's eventual-edge convention is exactly the actual graph conductance. -/
theorem conductance_eventually (x y : Vertex) :
    0 < graph.conductance x y ↔ ∃ n, ∀ m ≥ n, Edge m x.val y.val := by
  rw [conductance_pos_iff, edge_eventually]

@[simp] theorem no_loops (x : Vertex) : graph.conductance x x = 0 := by
  simp only [conductance]
  have h : ¬Adj x.val x.val := by rintro ⟨n, h, _⟩; exact h rfl
  exact ite_eq_right h

theorem support_subset_candidates (x : Vertex) : (row x).support ⊆ candidates x := by
  intro y hy
  have hn := Finsupp.mem_support_iff.mp hy
  rw [row_apply] at hn
  by_cases h : Adj x.val y.val
  · exact adj_mem_candidates x y h
  · exact False.elim (hn (ite_eq_right h))

theorem candidates_card_le (x : Vertex) : (candidates x).card ≤ 6 := by
  unfold candidates
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans (by
    simp [steps, e₁, e₂]))

theorem degree_le_six (x : Vertex) : (graph.neighbors x).card ≤ 6 := by
  exact (Finset.card_le_card (support_subset_candidates x)).trans (candidates_card_le x)

theorem mass_lower (x : Vertex) : 1 ≤ graph.mass x := by
  change (1 : ℝ) ≤ ∑ y ∈ (row x).support, row x y
  obtain ⟨y, hy⟩ := exists_neighbor x
  have hm : y ∈ (row x).support := Finsupp.mem_support_iff.mpr (by rw [hy]; norm_num)
  have h := Finset.single_le_sum (s := (row x).support) (f := fun y ↦ row x y)
    (fun y _ ↦ row_nonneg x y) hm
  simpa only [hy] using h

theorem mass_upper (x : Vertex) : graph.mass x ≤ 6 := by
  change (∑ y ∈ (row x).support, row x y) ≤ (6 : ℝ)
  have h : (∑ y ∈ (row x).support, row x y) ≤ ∑ _y ∈ (row x).support, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro y _
    rw [row_apply]
    split_ifs <;> norm_num
  have hn : ((row x).support.card : ℝ) ≤ 6 := by exact_mod_cast degree_le_six x
  exact h.trans (by simpa using hn)

/-- A finite-stage physical vertex, in the actual infinite union. -/
def ofStage (n : ℕ) (x : Point) (hx : x ∈ vertices n) : Vertex := ⟨x, n, hx⟩

theorem lift_stage_path {n : ℕ} {x y : Point} (h : Relation.ReflTransGen (Edge n) x y)
    (hx : x ∈ vertices n) (hy : y ∈ vertices n) :
    GraphHeatPositive.Reachable graph (ofStage n x hx) (ofStage n y hy) := by
  induction h with
  | refl => exact .refl
  | @tail b c hbc he ih =>
    exact (ih (edge_vertices he).1).tail
      ((conductance_pos_iff _ _).mpr ⟨n, he⟩)

theorem origin_reachable (x : Vertex) : GraphHeatPositive.Reachable graph origin x := by
  obtain ⟨n, hx⟩ := x.property
  exact lift_stage_path (stage_connected_to_zero n x.val hx) (zero_mem_vertices n) hx

/-- The actual graph is connected by finite paths of positive unit conductances. -/
theorem connected : GraphHeatPositive.Connected graph := by
  intro x y
  have hx := origin_reachable x
  have hy := origin_reachable y
  have hr : GraphHeatPositive.Reachable graph x origin := by
    induction hx with
    | refl => exact .refl
    | @tail b c _ he ih =>
      exact Relation.ReflTransGen.head (by simpa only [graph.symmetric] using he) ih
  exact hr.trans hy

/-- The increasingly remote extreme vertices belong to the literal infinite union. -/
def extreme (n : ℕ) : Vertex := ofStage n _ (extreme_vertices n).1

theorem extreme_injective : Function.Injective extreme := by
  intro n m h
  have he := congrArg (fun x : Vertex ↦ x.val.1) h
  have hp : (2 : ℤ) ^ n = 2 ^ m := by simpa [extreme, ofStage, e₁] using he
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 2)).injective hp

instance : Infinite Vertex := Infinite.of_injective extreme extreme_injective

/-- The literal finite stages, now viewed inside the infinite vertex type. -/
def stage (n : ℕ) : Finset Vertex := (vertices n).subtype IsVertex

@[simp] theorem mem_stage (n : ℕ) (x : Vertex) : x ∈ stage n ↔ x.val ∈ vertices n :=
  Finset.mem_subtype

theorem stage_mono : Monotone stage := by
  intro n m h x hx
  exact (mem_stage m x).mpr (vertices_mono h ((mem_stage n x).mp hx))

theorem stage_exhausts (x : Vertex) : ∃ n, x ∈ stage n := by
  obtain ⟨n, hn⟩ := x.property
  exact ⟨n, (mem_stage n x).mpr hn⟩

/-- Every actual vertex has nonnegative triangular coordinates. -/
theorem coordinates_nonneg (x : Vertex) : 0 ≤ x.val.1 ∧ 0 ≤ x.val.2 := by
  obtain ⟨n, hn⟩ := x.property
  exact ⟨(vertex_bounds hn).1, (vertex_bounds hn).2.1⟩

/-- Actual planar coordinates: the coordinate basis is the original unit triangle. -/
def embedding (p : Point) : ℝ × ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ))

@[simp] theorem embedding_zero : embedding 0 = 0 := by simp [embedding]

@[simp] theorem embedding_e₁ : embedding e₁ = (1, 0) := by simp [embedding, e₁]

@[simp] theorem embedding_e₂ : embedding e₂ = (1 / 2, Real.sqrt 3 / 2) := by
  simp [embedding, e₂]

theorem embedding_injective : Function.Injective embedding := by
  intro p q he
  have h₂ : (p.2 : ℝ) = q.2 := by
    apply mul_left_cancel₀ (show Real.sqrt 3 / 2 ≠ 0 by positivity)
    exact congrArg Prod.snd he
  have h₁ : (p.1 : ℝ) = q.1 := by
    have h := congrArg Prod.fst he
    change (p.1 : ℝ) + (p.2 : ℝ) / 2 = (q.1 : ℝ) + (q.2 : ℝ) / 2 at h
    linarith
  apply Prod.ext
  · exact_mod_cast h₁
  · exact_mod_cast h₂

theorem embedding_add (p q : Point) : embedding (p + q) = embedding p + embedding q := by
  ext <;> simp [embedding] <;> ring

theorem embedding_sub (p q : Point) : embedding (p - q) = embedding p - embedding q := by
  ext <;> simp [embedding] <;> ring

/-- Every actual graph edge is a Euclidean unit edge, with no extra diagonals. -/
theorem unit_edge (x y : Vertex) (h : 0 < graph.conductance x y) :
    ((embedding y.val).1 - (embedding x.val).1) ^ 2 +
      ((embedding y.val).2 - (embedding x.val).2) ^ 2 = 1 := by
  have hd := adj_displacement ((conductance_pos_iff x y).mp h)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hv : ((embedding (y.val - x.val)).1) ^ 2 +
      ((embedding (y.val - x.val)).2) ^ 2 = 1 := by
    simp only [steps, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with he | he | he | he | he | he <;> rw [he] <;>
      norm_num [embedding, e₁, e₂] <;> nlinarith
  simpa only [embedding_sub, Prod.fst_sub, Prod.snd_sub] using hv

/-- The full original mass is exactly the number of actual unit-conductance neighbors. -/
theorem mass_eq_degree (x : Vertex) : graph.mass x = (graph.neighbors x).card := by
  change (∑ y ∈ (row x).support, row x y) = ((row x).support.card : ℝ)
  calc
    _ = ∑ _y ∈ (row x).support, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro y hy
      have hn := Finsupp.mem_support_iff.mp hy
      rw [row_apply] at hn ⊢
      split_ifs with h
      · rfl
      · exact False.elim (hn (ite_eq_right h))
    _ = _ := by simp

/-- Every actual edge has the original normalized probability `1/degree`, not a cell rate. -/
theorem transition_on_edge (x y : Vertex) (h : Adj x.val y.val) :
    graph.transition x y = 1 / graph.mass x := by
  simp [LocallyFiniteGraph.WeightedGraph.transition, conductance, h]

/-- Controlled weights follow from the concrete unit edges and the proved mass bound. -/
theorem controlled_weights (x y : Vertex) (h : 0 < graph.conductance x y) :
    (1 : ℝ) / 6 ≤ graph.transition x y := by
  rw [transition_on_edge x y ((conductance_pos_iff x y).mp h)]
  exact one_div_le_one_div_of_le (graph.mass_pos x) (mass_upper x)

end PAM.InfiniteGasketGraph
