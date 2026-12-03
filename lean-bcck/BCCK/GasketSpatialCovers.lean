module
public import BCCK.GasketMetricComparison

/-! # Literal finite cell covers of the compact gasket at every scale -/

@[expose] public section
open Set
open scoped NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketSpatialCovers
open GasketCompactSet GasketAddresses GasketDilationSpace GasketInfinitePaths

abbrev Words (n : ℕ) := Fin n → Fin 3

/-- Extend a finite word by the root label; the first n cells alone are used. -/
def extension {n : ℕ} (a : Words n) (i : ℕ) : Fin 3 :=
  if hi : i < n then a ⟨i,hi⟩ else 0

theorem word_congr (a b : ℕ → Fin 3) (n : ℕ) (h : ∀ i < n, a i = b i) :
    word a n = word b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word, word, h n (Nat.lt_succ_self n),
      ih (fun i hi ↦ h i (hi.trans (Nat.lt_succ_self n)))]

/-- Each actual cell map goes from the original compact set to the original carrier. -/
def cellMap (n : ℕ) (a : Words n) (x : Compact) : Space :=
  inclusion ⟨word (extension a) n x.val,word_mem (extension a) n x.property⟩

def cell (n : ℕ) (a : Words n) : Set Space := range (cellMap n a)

def embeddedCompact : Set Space := range inclusion

theorem subset_compact (n : ℕ) (a : Words n) : cell n a ⊆ embeddedCompact := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

/-- The complete finite cover consists of precisely all length-n original cells. -/
theorem cover (n : ℕ) : embeddedCompact = ⋃ a : Words n, cell n a := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    let a : Words n := fun j ↦ address x j
    have h : word (extension a) n = word (address x) n := by
      apply word_congr
      intro j hj
      exact dite_eq_left hj
    apply mem_iUnion.mpr
    refine ⟨a,(tail^[n]) x, Subtype.ext ?_⟩
    change word (extension a) n ((tail^[n]) x).val = x.val
    rw [h]
    exact prefix_tail x n
  · exact iUnion_subset (subset_compact n)

theorem continuous_cellMap (n : ℕ) (a : Words n) : Continuous (cellMap n a) := by
  apply Continuous.subtype_mk
  exact (lipschitz_word (extension a) n).continuous.comp continuous_subtype_val

theorem compact_cell (n : ℕ) (a : Words n) : IsCompact (cell n a) := by
  let : CompactSpace Compact := isCompact_iff_compactSpace.mp compact.isCompact
  exact isCompact_range (continuous_cellMap n a)

theorem compact_embedded : IsCompact embeddedCompact := by
  let : CompactSpace Compact := isCompact_iff_compactSpace.mp compact.isCompact
  exact isCompact_range lipschitz_inclusion.continuous

theorem dist_cellMap_le (n : ℕ) (a : Words n) (x y : Compact) :
    dist (cellMap n a x) (cellMap n a y) ≤ (1/2:ℝ)^n * dist x y := by
  change dist (word (extension a) n x.val) (word (extension a) n y.val) ≤ _
  have h := (lipschitz_word (extension a) n).dist_le_mul x.val y.val
  simpa only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,Subtype.dist_eq] using h

/-- The original intrinsic diameter is bounded by length at the literal cell scale. -/
theorem intrinsic_cellMap_le (n : ℕ) (a : Words n) (x y : Compact) :
    GasketIntrinsicMetric.distance (cellMap n a x) (cellMap n a y) ≤
      (16*(Metric.diam (compact : Set Plane))^2) * (1/2:ℝ)^n := by
  let L := Metric.diam (compact : Set Plane)
  have h : dist x y ≤ L := Metric.dist_le_diam_of_mem compact.isCompact.isBounded
    x.property y.property
  calc
    _ ≤ 16*L*dist (cellMap n a x) (cellMap n a y) := GasketMetricComparison.intrinsic_le _ _
    _ ≤ 16*L*((1/2:ℝ)^n*dist x y) := mul_le_mul_of_nonneg_left
      (dist_cellMap_le n a x y) (by positivity)
    _ ≤ 16*L*((1/2:ℝ)^n*L) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ = _ := by ring

end BCCK.GasketSpatialCovers
