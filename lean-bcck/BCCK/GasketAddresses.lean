module
public import BCCK.GasketEdges
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual contraction addresses and vertex approximation of the compact gasket -/

@[expose] public section
open Set Filter Function
open scoped Topology NNReal
noncomputable section

namespace BCCK.GasketAddresses
open GasketCompactSet

abbrev Compact := ↥(compact : Set Plane)

/-- Each original compact point belongs to a genuine first-level contracted copy. -/
theorem decompose (x : Compact) : ∃ i : Fin 3, ∃ y : Compact, map i y.val = x.val := by
  let u : Plane := x.val
  have hfix := (fixed compact).mpr contracting_unionMaps.fixedPoint_isFixedPt
  have hx : u ∈ ⋃ i : Fin 3, map i '' (compact : Set Plane) :=
    (congrArg (fun U : Set Plane ↦ u ∈ U) hfix).mp x.property
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hx
  exact ⟨i,⟨y,hy⟩,he⟩

/-- Choose an actual first-level cell containing the point. -/
def label (x : Compact) : Fin 3 := (decompose x).choose

/-- The original inverse coordinate in the selected first-level cell. -/
def tail (x : Compact) : Compact := (decompose x).choose_spec.choose

theorem label_tail (x : Compact) : map (label x) (tail x).val = x.val :=
  (decompose x).choose_spec.choose_spec

/-- Successive original digits give an address with an actual compact remainder. -/
def address (x : Compact) (n : ℕ) : Fin 3 := label (tail^[n] x)

/-- Literal composition of the initial segment of an address, in outer-to-inner order. -/
def word (a : ℕ → Fin 3) : ℕ → Plane → Plane
  | 0 => id
  | n+1 => word a n ∘ map (a n)

theorem word_mem (a : ℕ → Fin 3) (n : ℕ) {x : Plane} (hx : x ∈ (compact : Set Plane)) :
    word a n x ∈ (compact : Set Plane) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (GasketEdges.map_mem (a n) hx)

/-- The genuine Euclidean contraction of the address prefix is exactly a power of one half. -/
theorem lipschitz_word (a : ℕ → Fin 3) (n : ℕ) :
    LipschitzWith ((1/2:ℝ≥0)^n) (word a n) := by
  induction n with
  | zero => simpa only [pow_zero,word] using (LipschitzWith.id : LipschitzWith 1 (@id Plane))
  | succ n ih =>
    simpa only [word,pow_succ] using (ih.comp (lipschitz_map (a n)))

theorem prefix_tail (x : Compact) (n : ℕ) :
    word (address x) n (tail^[n] x).val = x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [word,Function.comp_apply,Function.iterate_succ_apply',address,label_tail]
    exact ih

/-- An exact sequence of original cell vertices along the selected address. -/
def vertexApprox (x : Compact) (n : ℕ) : Compact :=
  ⟨word (address x) n (vertex 0),word_mem (address x) n (GasketEdges.vertex_mem 0)⟩

/-- The geometric bound uses the actual Euclidean compact diameter. -/
theorem vertex_error (x : Compact) (n : ℕ) :
    dist (vertexApprox x n) x ≤ (1/2:ℝ)^n * Metric.diam (compact : Set Plane) := by
  change dist (word (address x) n (vertex 0)) x.val ≤ _
  rw [← prefix_tail x n]
  refine ((lipschitz_word (address x) n).dist_le_mul (vertex 0) _).trans ?_
  rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem compact.isCompact.isBounded (GasketEdges.vertex_mem 0)
      (tail^[n] x).property) (by positivity)

/-- Every original compact point is the Euclidean limit of these genuine cell vertices. -/
theorem vertex_tendsto (x : Compact) : Tendsto (vertexApprox x) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).mul_const (Metric.diam (compact : Set Plane))
  rw [zero_mul] at h
  exact squeeze_zero (fun _ ↦ dist_nonneg) (vertex_error x) h

end BCCK.GasketAddresses
