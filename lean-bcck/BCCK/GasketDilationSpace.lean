module
public import BCCK.GasketCompactSet
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The one-sided infinite source gasket and its actual integer dilations -/

@[expose] public section
open Set Function TopologicalSpace MeasureTheory
noncomputable section

namespace BCCK.GasketDilationSpace
open GasketCompactSet

scoped instance : MeasurableSpace Plane := borel Plane
scoped instance : BorelSpace Plane := ⟨rfl⟩

/-- The actual source one-sided union of expanded copies of the compact Euclidean set. -/
def carrier : Set Plane := ⋃ m : ℕ, (fun x : Plane ↦ ((2:ℝ)^m) • x) '' (compact : Set Plane)

abbrev Space := ↥carrier

/-- The source infinite subset is Borel in the Euclidean plane. -/
theorem measurable_carrier : MeasurableSet carrier :=
  MeasurableSet.iUnion fun m ↦
    (compact.isCompact.image (show Continuous (fun x : Plane ↦ ((2:ℝ)^m) • x) from
      (continuous_id : Continuous (fun x : Plane ↦ x)).const_smul ((2:ℝ)^m))).measurableSet

/-- The origin is the first source vertex. -/
theorem map_zero (x : Plane) : map 0 x = (1/2:ℝ) • x := by
  simp [map, vertex]

/-- The zero-centered half map genuinely preserves the original compact copy. -/
theorem half_mem_compact {x : Plane} (hx : x ∈ (compact : Set Plane)) :
    (1/2:ℝ) • x ∈ (compact : Set Plane) := by
  have he := (fixed compact).mpr contracting_unionMaps.fixedPoint_isFixedPt
  rw [← map_zero, he]
  exact mem_iUnion.mpr ⟨0,mem_image_of_mem _ hx⟩

/-- Multiplication by two preserves the actual one-sided union. -/
theorem double_mem {x : Plane} (hx : x ∈ carrier) : (2:ℝ) • x ∈ carrier := by
  obtain ⟨m,y,hy,rfl⟩ := mem_iUnion.mp hx
  apply mem_iUnion.mpr
  refine ⟨m+1,y,hy,?_⟩
  change ((2:ℝ)^(m+1)) • y = (2:ℝ) • (((2:ℝ)^m) • y)
  rw [pow_succ', mul_smul]

/-- Division by two also preserves the actual union, including the zeroth copy. -/
theorem half_mem {x : Plane} (hx : x ∈ carrier) : (1/2:ℝ) • x ∈ carrier := by
  obtain ⟨m,y,hy,rfl⟩ := mem_iUnion.mp hx
  cases m with
  | zero =>
    have hm := half_mem_compact hy
    apply mem_iUnion.mpr
    exact ⟨0,(1/2:ℝ) • y,hm,by simp⟩
  | succ m =>
    apply mem_iUnion.mpr
    refine ⟨m,y,hy,?_⟩
    change ((2:ℝ)^m) • y = (1/2:ℝ) • (((2:ℝ)^(m+1)) • y)
    rw [pow_succ', mul_smul, ← mul_smul]
    norm_num

/-- Every positive integer power of the source dilation maps the full union into itself. -/
theorem power_mem {x : Plane} (hx : x ∈ carrier) (m : ℕ) : ((2:ℝ)^m) • x ∈ carrier := by
  induction m with
  | zero => simpa using hx
  | succ m hm =>
    rw [pow_succ', mul_smul]
    exact double_mem hm

/-- Every power of the inverse source dilation maps the full union into itself. -/
theorem half_power_mem {x : Plane} (hx : x ∈ carrier) (m : ℕ) :
    ((1/2:ℝ)^m) • x ∈ carrier := by
  induction m with
  | zero => simpa using hx
  | succ m hm =>
    rw [pow_succ', mul_smul]
    exact half_mem hm

/-- The integer dilation includes all negative powers on the same one-sided space. -/
theorem zpow_mem {x : Plane} (hx : x ∈ carrier) (n : ℤ) : ((2:ℝ)^n) • x ∈ carrier := by
  cases n with
  | ofNat m => simpa using power_mem hx m
  | negSucc m =>
    simpa only [zpow_negSucc, inv_pow, one_div] using half_power_mem hx (m+1)

/-- The actual integer dilation as a measurable equivalence of the Euclidean Borel realization. -/
def dilation (n : ℤ) : Space ≃ᵐ Space where
  toFun x := ⟨((2:ℝ)^n) • x.val,zpow_mem x.property n⟩
  invFun x := ⟨((2:ℝ)^(-n)) • x.val,zpow_mem x.property (-n)⟩
  left_inv x := by
    apply Subtype.ext
    change ((2:ℝ)^(-n)) • ((2:ℝ)^n) • x.val = x.val
    rw [← mul_smul, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_smul]
  right_inv x := by
    apply Subtype.ext
    change ((2:ℝ)^n) • ((2:ℝ)^(-n)) • x.val = x.val
    rw [← mul_smul, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_smul]
  measurable_toFun := by
    exact ((continuous_subtype_val : Continuous (fun x : Space ↦ x.val)).const_smul
      ((2:ℝ)^n)).measurable.subtype_mk
  measurable_invFun := by
    change Measurable (fun x : Space ↦ (⟨((2:ℝ)^(-n)) • x.val,zpow_mem x.property (-n)⟩ : Space))
    exact ((continuous_subtype_val : Continuous (fun x : Space ↦ x.val)).const_smul
      ((2:ℝ)^(-n))).measurable.subtype_mk

/-- The Euclidean distance on the same source carrier scales exactly at every integer order. -/
theorem dist_dilation (n : ℤ) (x y : Space) :
    dist (dilation n x) (dilation n y) = (2:ℝ)^n * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq]
  change dist (((2:ℝ)^n) • x.val) (((2:ℝ)^n) • y.val) =
    (2:ℝ)^n * dist x.val y.val
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (zpow_nonneg (by norm_num) _)]

end BCCK.GasketDilationSpace
