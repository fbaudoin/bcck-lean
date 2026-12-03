module
public import BCCK.GasketCellMassComparison

/-! # Uniform measure bounds at the unit spatial scale on the infinite gasket -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUnitVolume
open GasketDilationSpace GasketInfinitePaths GasketSpatialCovers GasketSetCorollaries
  GasketNormalizedMeasure

local notation "d" => hausdorffExponent

def expanded (m : ℕ) : Set Space := dilation (m:ℤ) '' embeddedCompact

theorem expanded_cover (m n : ℕ) :
    expanded m = ⋃ v : Words n, dilation (m:ℤ) '' cell n v := by
  unfold expanded
  simp only [← image_iUnion,← cover]

theorem expanded_monotone : Monotone expanded := by
  intro m n hmn
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := GasketMetricComparison.enlarge m n hmn x
  exact ⟨inclusion y,mem_range_self y,hy⟩

theorem expanded_full : (⋃ m, expanded m) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨m,y,hy⟩ := exists_cell x
  exact mem_iUnion.mpr ⟨m,inclusion y,mem_range_self y,hy⟩

theorem two_pow_factor (m : ℕ) :
    (ENNReal.ofReal ((2:ℝ)^m))^d = (3:ℝ≥0∞)^m := by
  have h := factor (m:ℤ)
  simpa only [zpow_natCast,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_ofNat] using h

private theorem upper_expanded_cell (A : ℝ≥0∞) (m : ℕ) (v : Words m)
    (hv : normalized (cell m v) ≤ A*(3:ℝ≥0∞)⁻¹^m) :
    normalized (dilation (m:ℤ) '' cell m v) ≤ A := by
  rw [image_mass,zpow_natCast,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),
    ENNReal.ofReal_ofNat]
  refine (mul_le_mul' le_rfl hv).trans_eq ?_
  rw [mul_left_comm,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,mul_one]

private theorem upper_one_expansion (A : ℝ≥0∞)
    (hA : ∀ m (v : Words m), normalized (cell m v) ≤ A*(3:ℝ≥0∞)⁻¹^m)
    (s : Set Space) (hm : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1) (m : ℕ) :
    normalized (s ∩ expanded m) ≤ 49*A := by
  classical
  by_cases hz : s ∩ expanded m = ∅
  · rw [hz,measure_empty]
    exact bot_le
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hz
  obtain ⟨v,u,hu,he⟩ := mem_iUnion.mp ((expanded_cover m m) ▸ hz.2)
  have hcov : s ∩ expanded m ⊆
      ⋃ w : ↥(GasketCellNeighborhood.nearby m v), dilation (m:ℤ) '' cell m w.val := by
    intro y hy
    obtain ⟨w,x,hx,hyx⟩ := mem_iUnion.mp ((expanded_cover m m) ▸ hy.2)
    have hdist := hm _ hz.1 _ hy.1
    rw [← he,← hyx,dist_dilation,zpow_natCast] at hdist
    have hsmall : dist u x ≤ (1/2:ℝ)^m := by
      have hpos : 0 < (2:ℝ)^m := pow_pos (by norm_num) _
      rw [one_div,inv_pow,← one_div]
      exact (le_div_iff₀' hpos).mpr hdist
    have hw := GasketCellNeighborhood.of_distance m v w hu hx hsmall
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,x,hx,hyx⟩
  calc
    _ ≤ normalized (⋃ w : ↥(GasketCellNeighborhood.nearby m v), dilation (m:ℤ) '' cell m w.val) :=
      measure_mono hcov
    _ ≤ ∑' w : ↥(GasketCellNeighborhood.nearby m v),
        normalized (dilation (m:ℤ) '' cell m w.val) := measure_iUnion_le _
    _ ≤ ∑' _ : ↥(GasketCellNeighborhood.nearby m v), A :=
      tsum_le_tsum fun w ↦ upper_expanded_cell A m w.val (hA m w.val)
    _ ≤ 49*A := by
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast GasketCellNeighborhood.card_nearby m v) le_rfl

/-- A uniform bound for all sets whose Euclidean pair distances are at most one. -/
theorem upper_unit : ∃ U : ℝ≥0∞, U < ∞ ∧ ∀ s : Set Space,
    (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 1) → normalized s ≤ U := by
  obtain ⟨C,hC,h⟩ := GasketCellMassComparison.bounds
  let A := (ENNReal.ofReal C)^d
  have hfin : A < ∞ := ENNReal.rpow_lt_top_of_nonneg exponent_pos.le ENNReal.ofReal_ne_top
  refine ⟨49*A,ENNReal.mul_lt_top (by norm_num) hfin,?_⟩
  intro s hs
  have hmono : Monotone (fun m ↦ s ∩ expanded m) :=
    fun _ _ hmn ↦ inter_subset_inter_right s (expanded_monotone hmn)
  rw [show s = ⋃ m, s ∩ expanded m by rw [← inter_iUnion,expanded_full,inter_univ],
    hmono.measure_iUnion]
  exact iSup_le (upper_one_expansion A (fun m v ↦ (h m v).2) s hs)

end BCCK.GasketUnitVolume
