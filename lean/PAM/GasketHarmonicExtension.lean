module

public import PAM.GasketStageGeometry
public import PAM.FiniteGraph

/-! # Actual one-step harmonic extension on the gasket

Outer values a,b,c are at (0,0),(2,0),(0,2); midpoint values u,v,w
are at (1,0),(0,1),(1,1). Each actual unit edge is counted once.
The effective conductance factor is 3/5. Barlow printed p.78's 5/3
conductance is inconsistent with its following resistance and energy formulas.
-/

@[expose] public section
open scoped Classical BigOperators
noncomputable section
namespace PAM.GasketHarmonicExtension
open GasketFiniteCells

def boundaryEnergy (a b c : ℝ) : ℝ := (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2

def sixEnergy (a b c u v w : ℝ) : ℝ :=
  boundaryEnergy a u v + boundaryEnergy u b w + boundaryEnergy v w c

def midpoint₁ (a b c : ℝ) : ℝ := (2 * a + 2 * b + c) / 5
def midpoint₂ (a b c : ℝ) : ℝ := (2 * a + b + 2 * c) / 5
def midpoint₃ (a b c : ℝ) : ℝ := (a + 2 * b + 2 * c) / 5

def excess (u v w : ℝ) : ℝ :=
  (u - v) ^ 2 + (u - w) ^ 2 + (v - w) ^ 2 + 2 * (u ^ 2 + v ^ 2 + w ^ 2)

theorem excess_nonneg (u v w : ℝ) : 0 ≤ excess u v w := by
  unfold excess
  positivity

/-- Exact square completion for all six real vertex values. -/
theorem square_completion (a b c u v w : ℝ) :
    sixEnergy a b c u v w = (3 / 5 : ℝ) * boundaryEnergy a b c +
      excess (u - midpoint₁ a b c) (v - midpoint₂ a b c) (w - midpoint₃ a b c) := by
  unfold sixEnergy boundaryEnergy excess midpoint₁ midpoint₂ midpoint₃
  ring

/-- The actual three interior harmonic equations, with degree four. -/
theorem harmonic_equations (a b c : ℝ) :
    4 * midpoint₁ a b c = a + b + midpoint₂ a b c + midpoint₃ a b c ∧
    4 * midpoint₂ a b c = a + c + midpoint₁ a b c + midpoint₃ a b c ∧
    4 * midpoint₃ a b c = b + c + midpoint₁ a b c + midpoint₂ a b c := by
  unfold midpoint₁ midpoint₂ midpoint₃
  constructor <;> [ring; constructor <;> ring]

theorem minimum (a b c u v w : ℝ) :
    (3 / 5 : ℝ) * boundaryEnergy a b c ≤ sixEnergy a b c u v w := by
  rw [square_completion]
  exact le_add_of_nonneg_right (excess_nonneg _ _ _)

theorem minimizer_energy (a b c : ℝ) :
    sixEnergy a b c (midpoint₁ a b c) (midpoint₂ a b c) (midpoint₃ a b c) =
      (3 / 5 : ℝ) * boundaryEnergy a b c := by
  rw [square_completion]
  simp [excess]

theorem equality_iff (a b c u v w : ℝ) :
    sixEnergy a b c u v w = (3 / 5 : ℝ) * boundaryEnergy a b c ↔
      u = midpoint₁ a b c ∧ v = midpoint₂ a b c ∧ w = midpoint₃ a b c := by
  constructor
  · intro he
    rw [square_completion] at he
    have h0 : excess (u - midpoint₁ a b c) (v - midpoint₂ a b c)
        (w - midpoint₃ a b c) = 0 := by linarith
    unfold excess at h0
    have h₁ := sq_nonneg (u - midpoint₁ a b c)
    have h₂ := sq_nonneg (v - midpoint₂ a b c)
    have h₃ := sq_nonneg (w - midpoint₃ a b c)
    have h₄ := sq_nonneg ((u - midpoint₁ a b c) - (v - midpoint₂ a b c))
    have h₅ := sq_nonneg ((u - midpoint₁ a b c) - (w - midpoint₃ a b c))
    have h₆ := sq_nonneg ((v - midpoint₂ a b c) - (w - midpoint₃ a b c))
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact minimizer_energy a b c

/-- Actual finite-stage ordered-pair energy, with exactly the manuscript's half factor. -/
def orderedEnergy (n : ℕ) (f : Point → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ vertices n, ∑ y ∈ vertices n,
    if Edge n x y then (f y - f x) ^ 2 else 0

/-- The stage-zero energy is the three genuine unit edges of the original triangle. -/
theorem orderedEnergy_zero (f : Point → ℝ) :
    orderedEnergy 0 f = boundaryEnergy (f 0) (f e₁) (f e₂) := by
  norm_num [or_and_right, exists_or, Finset.sum_insert, Prod.ext_iff, orderedEnergy,
    vertices, cells, corners, Edge, e₁, e₂,
    show (0 : Point) = ((0 : ℤ), (0 : ℤ)) from rfl, boundaryEnergy]
  ring

/-- The six-vertex formula is exactly the actual stage-one unit-edge energy. -/
theorem orderedEnergy_one (f : Point → ℝ) :
    orderedEnergy 1 f = sixEnergy (f 0) (f (2 • e₁)) (f (2 • e₂))
      (f e₁) (f e₂) (f (e₁ + e₂)) := by
  norm_num [or_and_right, exists_or, Finset.sum_insert, Prod.ext_iff, orderedEnergy,
    vertices, cells, corners, Edge, e₁, e₂,
    show (0 : Point) = ((0 : ℤ), (0 : ℤ)) from rfl, sixEnergy, boundaryEnergy]
  ring


/-- The literal finite-stage vertex type. -/
abbrev StageVertex (n : ℕ) := ↥(vertices n)

/-- The actual unit-conductance finite stage, with its own finite boundary degrees. -/
def finiteGraph (n : ℕ) : FiniteGraph.WeightedGraph (StageVertex n) where
  conductance x y := if Edge n x.val y.val then 1 else 0
  symmetric x y := by
    congr 1
    exact propext ⟨edge_symmetric, edge_symmetric⟩
  nonneg x y := by split_ifs <;> norm_num
  mass_pos x := by
    obtain ⟨y, hy, he⟩ := GasketFiniteCells.exists_neighbor x.property
    have hp : (1 : ℝ) ≤ ∑ z : StageVertex n, if Edge n x.val z.val then 1 else 0 := by
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun z : StageVertex n ↦ if Edge n x.val z.val then (1 : ℝ) else 0)
        (fun z _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (⟨y, hy⟩ : StageVertex n))
      simpa only [ite_eq_left he] using h
    linarith

/-- Agreement with the existing complex finite-graph Dirichlet normalization, for real data. -/
theorem finiteGraph_energy (n : ℕ) (f : Point → ℝ) :
    (finiteGraph n).dirichletEnergy (fun x ↦ (f x.val : ℂ)) = orderedEnergy n f := by
  unfold FiniteGraph.WeightedGraph.dirichletEnergy orderedEnergy
  congr 1
  change (∑ x : StageVertex n, ∑ y : StageVertex n,
    (if Edge n x.val y.val then (1 : ℝ) else 0) *
      ‖(f y.val : ℂ) - (f x.val : ℂ)‖ ^ 2) = _
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ite_mul, one_mul, zero_mul]
  trans ∑ x ∈ vertices n, ∑ y : StageVertex n,
    if Edge n x y.val then (f y.val - f x) ^ 2 else 0
  · exact Finset.sum_coe_sort (vertices n) (fun x ↦ ∑ y : StageVertex n,
      if Edge n x y.val then (f y.val - f x) ^ 2 else 0)
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_coe_sort (vertices n) (fun y ↦
    if Edge n x y then (f y - f x) ^ 2 else 0)


/-- A cell's three literal physical corner vertices. -/
def triangle (a : Point) : Finset Point := corners.image (fun c ↦ a + c)

/-- All six orientations of the three unit edges of one actual cell. -/
def directed (a : Point) : Finset (Point × Point) :=
  {(a, a + e₁), (a + e₁, a), (a, a + e₂), (a + e₂, a),
    (a + e₁, a + e₂), (a + e₂, a + e₁)}

theorem mem_directed (a x y : Point) :
    (x, y) ∈ directed a ↔ x ≠ y ∧ x ∈ triangle a ∧ y ∈ triangle a := by
  constructor
  · intro h
    simp only [directed, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [triangle, corners, e₁, e₂, Prod.ext_iff]
  · rintro ⟨hne, hx, hy⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [directed]

/-- Two distinct upward unit cells cannot share a genuine edge. -/
theorem anchor_unique {a b x y : Point} (hne : x ≠ y)
    (hax : x ∈ triangle a) (hay : y ∈ triangle a)
    (hbx : x ∈ triangle b) (hby : y ∈ triangle b) : a = b := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hax
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hay
  obtain ⟨p, hp, he₁⟩ := Finset.mem_image.mp hbx
  obtain ⟨q, hq, he₂⟩ := Finset.mem_image.mp hby
  have hx₁ := congrArg Prod.fst he₁
  have hx₂ := congrArg Prod.snd he₁
  have hy₁ := congrArg Prod.fst he₂
  have hy₂ := congrArg Prod.snd he₂
  clear hax hay hbx hby he₁ he₂
  rw [Prod.ext_iff]
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hu hv hp hq
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
    | exact (hne rfl).elim
    | simp only [e₁, e₂, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
        at hx₁ hx₂ hy₁ hy₂
      omega

theorem directed_disjoint {a b : Point} (hne : a ≠ b) : Disjoint (directed a) (directed b) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x, y⟩ hx hy
  have ha := (mem_directed a x y).mp hx
  have hb := (mem_directed b x y).mp hy
  exact hne (anchor_unique ha.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2)

/-- Every actual ordered edge occurs in precisely one unit cell. -/
theorem stage_directed (n : ℕ) :
    ((vertices n).product (vertices n)).filter (fun p ↦ Edge n p.1 p.2) =
      (cells n).biUnion directed := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_biUnion, mem_directed]
  constructor
  · rintro ⟨_, hne, a, ha, hx, hy⟩
    exact ⟨a, ha, hne, hx, hy⟩
  · rintro ⟨a, ha, hne, hx, hy⟩
    have he : Edge n x y := ⟨hne, a, ha, hx, hy⟩
    exact ⟨edge_vertices he, he⟩

theorem directed_energy (a : Point) (f : Point → ℝ) :
    ∑ p ∈ directed a, (f p.2 - f p.1) ^ 2 =
      2 * boundaryEnergy (f a) (f (a + e₁)) (f (a + e₂)) := by
  simp [directed, Finset.sum_insert, e₁, e₂, Prod.ext_iff, boundaryEnergy]
  ring

/-- Cell energy counts each actual unordered unit edge exactly once. -/
def cellEnergy (n : ℕ) (f : Point → ℝ) : ℝ :=
  ∑ a ∈ cells n, boundaryEnergy (f a) (f (a + e₁)) (f (a + e₂))

theorem orderedEnergy_eq_cellEnergy (n : ℕ) (f : Point → ℝ) :
    orderedEnergy n f = cellEnergy n f := by
  have hs : (∑ x ∈ vertices n, ∑ y ∈ vertices n,
      if Edge n x y then (f y - f x) ^ 2 else 0) =
      ∑ p ∈ (cells n).biUnion directed, (f p.2 - f p.1) ^ 2 := by
    rw [← stage_directed, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  unfold orderedEnergy cellEnergy
  rw [hs, Finset.sum_biUnion (fun a _ b _ hab ↦ directed_disjoint hab)]
  simp_rw [directed_energy]
  rw [← Finset.mul_sum]
  ring

end PAM.GasketHarmonicExtension
