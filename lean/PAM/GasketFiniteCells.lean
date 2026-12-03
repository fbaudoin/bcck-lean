module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # The finite cells of the actual infinite pre-Sierpiński gasket

Source: Barlow, *Random Walks and Heat Kernels on Graphs*, §2.9, printed
pp.75–76 (supplied chapter PDF pp.38–39). We use triangular-lattice coordinates:
`(i,j)` represents `i*(1,0)+j*(1/2,sqrt(3)/2)`. The three positive translates
at each scale give the nested finite graphs in the description and Figure 2.3.
The printed p.75 IFS has a minus sign inconsistent with its positive nested
triangles, and prints `3^(-n)` once where the later construction uses `2^(-n)`.
We do not assert equality with that malformed IFS. Our positive-translation
recursion is the canonical graph described on p.76 and in the figures.

Cells are unit upward triangles, not filled Euclidean triangles. An edge joins
distinct corners of one such cell. Edges persist under all later stages.
No heat-kernel, volume-growth or resistance estimate is assumed here.
-/

@[expose] public section
open scoped Classical
noncomputable section
namespace PAM.GasketFiniteCells

abbrev Point := ℤ × ℤ

def e₁ : Point := (1, 0)
def e₂ : Point := (0, 1)

def corners : Finset Point := {0, e₁, e₂}

/-- Anchors of all unit triangles in the side-`2^n` finite gasket. -/
def cells : ℕ → Finset Point
  | 0 => {0}
  | n + 1 => cells n ∪ (cells n).image (fun a ↦ (2 ^ n : ℤ) • e₁ + a) ∪
      (cells n).image (fun a ↦ (2 ^ n : ℤ) • e₂ + a)

/-- The actual vertices of the finite union of unit cells. -/
def vertices (n : ℕ) : Finset Point :=
  (cells n).biUnion (fun a ↦ corners.image (fun b ↦ a + b))

/-- Edges at stage `n`, with no loops or edge multiplicities. -/
def Edge (n : ℕ) (x y : Point) : Prop :=
  x ≠ y ∧ ∃ a ∈ cells n, x ∈ corners.image (fun b ↦ a + b) ∧
    y ∈ corners.image (fun b ↦ a + b)

def Adj (x y : Point) : Prop := ∃ n, Edge n x y

theorem cells_subset (n : ℕ) : cells n ⊆ cells (n + 1) := by
  intro a ha
  exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)

theorem cells_mono : Monotone cells := monotone_nat_of_le_succ cells_subset

theorem mem_vertices (n : ℕ) (x : Point) :
    x ∈ vertices n ↔ ∃ a ∈ cells n, ∃ b ∈ corners, a + b = x := by
  simp [vertices]

theorem zero_mem_cells (n : ℕ) : (0 : Point) ∈ cells n := by
  exact cells_mono (Nat.zero_le n) (by simp [cells])

theorem zero_mem_vertices (n : ℕ) : (0 : Point) ∈ vertices n := by
  exact (mem_vertices n 0).mpr ⟨0, zero_mem_cells n, 0, by simp [corners], by simp⟩

theorem vertices_mono : Monotone vertices := by
  intro n m h x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_vertices n x).mp hx
  exact (mem_vertices m _).mpr ⟨a, cells_mono h ha, b, hb, rfl⟩

theorem edge_mono {n m : ℕ} (hnm : n ≤ m) {x y : Point} (h : Edge n x y) :
    Edge m x y := by
  obtain ⟨hne, a, ha, hx, hy⟩ := h
  exact ⟨hne, a, cells_mono hnm ha, hx, hy⟩

theorem edge_symmetric {n : ℕ} {x y : Point} (h : Edge n x y) : Edge n y x := by
  obtain ⟨hne, a, ha, hx, hy⟩ := h
  exact ⟨hne.symm, a, ha, hy, hx⟩

theorem adj_symmetric {x y : Point} (h : Adj x y) : Adj y x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, edge_symmetric hn⟩

theorem edge_vertices {n : ℕ} {x y : Point} (h : Edge n x y) :
    x ∈ vertices n ∧ y ∈ vertices n := by
  obtain ⟨_, a, ha, hx, hy⟩ := h
  constructor <;> exact Finset.mem_biUnion.mpr ⟨a, ha, by assumption⟩

theorem edge_eventually {x y : Point} :
    Adj x y ↔ ∃ n, ∀ m ≥ n, Edge m x y := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun m hm ↦ edge_mono hm hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn n le_rfl⟩

/-- The six possible triangular-lattice displacements, before selecting actual cells. -/
def steps : Finset Point := {e₁, -e₁, e₂, -e₂, e₁ - e₂, e₂ - e₁}

theorem edge_displacement {n : ℕ} {x y : Point} (h : Edge n x y) : y - x ∈ steps := by
  obtain ⟨hne, a, _, hx, hy⟩ := h
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    simp_all [steps, e₁, e₂, Prod.ext_iff]

/-- Actual adjacency is contained in a fixed six-element row, not an assumed degree bound. -/
theorem adj_displacement {x y : Point} (h : Adj x y) : y - x ∈ steps := by
  obtain ⟨n, hn⟩ := h
  exact edge_displacement hn

theorem mem_vertices_succ (n : ℕ) (x : Point) :
    x ∈ vertices (n + 1) ↔ x ∈ vertices n ∨
      (∃ y ∈ vertices n, (2 ^ n : ℤ) • e₁ + y = x) ∨
      ∃ y ∈ vertices n, (2 ^ n : ℤ) • e₂ + y = x := by
  simp only [mem_vertices, cells, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨a, ((ha | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩), b, hb, rfl⟩
    · exact Or.inl ⟨a, ha, b, hb, rfl⟩
    · exact Or.inr (Or.inl ⟨c + b, ⟨c, hc, b, hb, rfl⟩, (add_assoc _ _ _).symm⟩)
    · exact Or.inr (Or.inr ⟨c + b, ⟨c, hc, b, hb, rfl⟩, (add_assoc _ _ _).symm⟩)
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩ |
        ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩)
    · exact ⟨a, Or.inl (Or.inl ha), b, hb, rfl⟩
    · exact ⟨_, Or.inl (Or.inr ⟨a, ha, rfl⟩), b, hb, add_assoc _ _ _⟩
    · exact ⟨_, Or.inr ⟨a, ha, rfl⟩, b, hb, add_assoc _ _ _⟩

/-- Both non-origin extreme vertices of every finite stage are present. -/
theorem extreme_vertices (n : ℕ) :
    (2 ^ n : ℤ) • e₁ ∈ vertices n ∧ (2 ^ n : ℤ) • e₂ ∈ vertices n := by
  induction n with
  | zero => simp [vertices, cells, corners]
  | succ n ih =>
    constructor
    · apply (mem_vertices_succ n _).mpr
      right; left
      refine ⟨_, ih.1, ?_⟩
      ext <;> simp [e₁, pow_succ]; ring
    · apply (mem_vertices_succ n _).mpr
      right; right
      refine ⟨_, ih.2, ?_⟩
      ext <;> simp [e₂, pow_succ]; ring

/-- Every cell copy at the next scale is present, with its original unit edges. -/
theorem translated_cell (n : ℕ) (v : Point) (hv : v = e₁ ∨ v = e₂)
    {a : Point} (ha : a ∈ cells n) : (2 ^ n : ℤ) • v + a ∈ cells (n + 1) := by
  rcases hv with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

theorem translated_edge (n : ℕ) (v : Point) (hv : v = e₁ ∨ v = e₂)
    {x y : Point} (h : Edge n x y) :
    Edge (n + 1) ((2 ^ n : ℤ) • v + x) ((2 ^ n : ℤ) • v + y) := by
  obtain ⟨hne, a, ha, hx, hy⟩ := h
  refine ⟨fun he ↦ hne (add_left_cancel he), _, translated_cell n v hv ha, ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨b, hb, add_assoc _ _ _⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨b, hb, add_assoc _ _ _⟩

/-- Each finite graph is connected by its actual cell edges. -/
theorem stage_connected_to_zero (n : ℕ) (x : Point) (hx : x ∈ vertices n) :
    Relation.ReflTransGen (Edge n) 0 x := by
  induction n generalizing x with
  | zero =>
    have hc : x ∈ corners := by simpa [vertices, cells] using hx
    by_cases he : (0 : Point) = x
    · subst x; exact .refl
    · exact .single ⟨he, 0, by simp [cells], by simp [corners], by simpa using hc⟩
  | succ n ih =>
    rcases (mem_vertices_succ n x).mp hx with hx | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Relation.ReflTransGen.mono (fun _ _ h ↦ edge_mono (Nat.le_succ n) h) _ _ (ih x hx)
    · have ha := Relation.ReflTransGen.mono
        (fun _ _ h ↦ edge_mono (Nat.le_succ n) h) _ _ (ih _ (extreme_vertices n).1)
      have hb := ih y hy
      have hc : Relation.ReflTransGen (Edge (n + 1)) ((2 ^ n : ℤ) • e₁)
          ((2 ^ n : ℤ) • e₁ + y) := by
        simpa only [Function.onFun, add_zero] using Relation.ReflTransGen.lift
          (fun p ↦ (2 ^ n : ℤ) • e₁ + p)
          (fun _ _ h ↦ translated_edge n e₁ (Or.inl rfl) h) 0 y hb
      exact ha.trans hc
    · have ha := Relation.ReflTransGen.mono
        (fun _ _ h ↦ edge_mono (Nat.le_succ n) h) _ _ (ih _ (extreme_vertices n).2)
      have hb := ih y hy
      have hc : Relation.ReflTransGen (Edge (n + 1)) ((2 ^ n : ℤ) • e₂)
          ((2 ^ n : ℤ) • e₂ + y) := by
        simpa only [Function.onFun, add_zero] using Relation.ReflTransGen.lift
          (fun p ↦ (2 ^ n : ℤ) • e₂ + p)
          (fun _ _ h ↦ translated_edge n e₂ (Or.inr rfl) h) 0 y hb
      exact ha.trans hc

/-- Every finite-stage vertex has an actual incident unit-cell edge. -/
theorem exists_neighbor {n : ℕ} {x : Point} (hx : x ∈ vertices n) :
    ∃ y ∈ vertices n, Edge n x y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_vertices n x).mp hx
  by_cases hb0 : b = 0
  · refine ⟨a + e₁, (mem_vertices n _).mpr ⟨a, ha, e₁, by simp [corners], rfl⟩, ?_⟩
    refine ⟨?_, a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩,
      Finset.mem_image.mpr ⟨e₁, by simp [corners], rfl⟩⟩
    simp [hb0, e₁, Prod.ext_iff]
  · refine ⟨a + 0, (mem_vertices n _).mpr ⟨a, ha, 0, by simp [corners], rfl⟩, ?_⟩
    exact ⟨fun he ↦ hb0 (add_left_cancel he), a, ha,
      Finset.mem_image.mpr ⟨b, hb, rfl⟩,
      Finset.mem_image.mpr ⟨0, by simp [corners], rfl⟩⟩

/-- Cell anchors lie in the positive side-`2^n` triangle, one unit below its outer edge. -/
theorem cell_bounds (n : ℕ) {a : Point} (ha : a ∈ cells n) :
    0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 + 1 ≤ (2 : ℤ) ^ n := by
  induction n generalizing a with
  | zero =>
    have h : a = 0 := by simpa [cells] using ha
    subst a
    norm_num
  | succ n ih =>
    have hp : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) _
    simp only [cells, Finset.mem_union, Finset.mem_image] at ha
    rcases ha with (ha | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih ha
      rw [pow_succ]
      exact ⟨h₁, h₂, by omega⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih hb
      simp only [Prod.fst_add, Prod.smul_fst, e₁, zsmul_eq_mul, Int.cast_id, mul_one,
        Prod.snd_add, Prod.smul_snd, mul_zero, zero_add, pow_succ]
      exact ⟨by omega, h₂, by omega⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih hb
      simp only [Prod.fst_add, Prod.smul_fst, e₂, zsmul_eq_mul, Int.cast_id, mul_zero, zero_add,
        Prod.snd_add, Prod.smul_snd, mul_one, pow_succ]
      exact ⟨h₁, by omega, by omega⟩

/-- Every finite-stage vertex is in the actual positive bounding triangle. -/
theorem vertex_bounds {n : ℕ} {x : Point} (hx : x ∈ vertices n) :
    0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ (2 : ℤ) ^ n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_vertices n x).mp hx
  obtain ⟨h₁, h₂, h₃⟩ := cell_bounds n ha
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl <;> simp only [e₁, e₂, Prod.fst_add, Prod.snd_add,
    Prod.fst_zero, Prod.snd_zero] <;> omega

/-- The three copies of the cell-anchor set do not overlap. -/
theorem cells_card (n : ℕ) : (cells n).card = 3 ^ n := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    let A := (cells n).image (fun a ↦ (2 ^ n : ℤ) • e₁ + a)
    let B := (cells n).image (fun a ↦ (2 ^ n : ℤ) • e₂ + a)
    have h₀A : Disjoint (cells n) A := by
      apply Finset.disjoint_left.mpr
      intro a ha hA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hA
      have ha' := cell_bounds n ha
      have hb' := cell_bounds n hb
      simp only [e₁, Prod.fst_add, Prod.smul_fst, zsmul_eq_mul, Int.cast_id, mul_one,
        Prod.snd_add, Prod.smul_snd, mul_zero, zero_add] at ha'
      omega
    have h₀B : Disjoint (cells n) B := by
      apply Finset.disjoint_left.mpr
      intro a ha hB
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
      have ha' := cell_bounds n ha
      have hb' := cell_bounds n hb
      simp only [e₂, Prod.fst_add, Prod.smul_fst, zsmul_eq_mul, Int.cast_id, mul_zero, zero_add,
        Prod.snd_add, Prod.smul_snd, mul_one] at ha'
      omega
    have hAB : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a hA hB
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hB
      have hb' := cell_bounds n hb
      have hc' := cell_bounds n hc
      have he' := congrArg Prod.fst he
      simp only [e₁, e₂, Prod.fst_add, Prod.smul_fst, zsmul_eq_mul, Int.cast_id, mul_one,
        mul_zero, zero_add] at he'
      omega
    change ((cells n ∪ A) ∪ B).card = _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h₀B, hAB⟩),
      Finset.card_union_of_disjoint h₀A]
    have hA : A.card = (cells n).card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)
    have hB : B.card = (cells n).card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)
    rw [hA, hB, ih, pow_succ]
    omega

end PAM.GasketFiniteCells
