module

public import BCCK.GasketMetricComparison
public import BCCK.GasketProperness
public import BCCK.GasketCellGluing
public import BCCK.GasketSpatialCovers

/-! # Two-corner control of separation from the original compact gasket -/

@[expose] public section
open Set MeasureTheory
open scoped BigOperators BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCompactBoundaryDistance
open GasketDilationSpace GasketCompactSet GasketAddresses GasketBarycentric
open GasketCellGluing GasketSpatialCovers

local notation "K" => embeddedCompact
local notation "ι" => GasketInfinitePaths.inclusion

theorem isCompact_embedded : IsCompact K := by
  let : CompactSpace Compact := isCompact_iff_compactSpace.mp compact.isCompact
  exact isCompact_range GasketInfinitePaths.lipschitz_inclusion.continuous

theorem measurable_embedded : MeasurableSet K := isCompact_embedded.measurableSet

private theorem weight_smul (j : Fin 3) (hj : j ≠ 0) (c : ℝ) (z : Plane) :
    weight j (c • z) = c*weight j z := by
  fin_cases j
  · exact False.elim (hj rfl)
  · change (c • z) 0-(c • z) 1/Real.sqrt 3 = c*(z 0-z 1/Real.sqrt 3)
    rw [PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  · change 2*(c • z) 1/Real.sqrt 3 = c*(2*z 1/Real.sqrt 3)
    rw [PiLp.smul_apply,smul_eq_mul]
    ring

private theorem outer_weight_aux (n : ℕ) (z : Compact)
    (hz : (2:ℝ)^n • z.val ∉ (compact : Set Plane)) :
    ∃ j : Fin 3, j ≠ 0 ∧ 1 ≤ weight j ((2:ℝ)^n • z.val) := by
  induction n generalizing z with
  | zero =>
    exact False.elim (hz (by simpa only [pow_zero,one_smul] using z.property))
  | succ n ih =>
    obtain ⟨i,u,hu⟩ := GasketAddresses.decompose z
    by_cases hi : i = 0
    · subst i
      have he : (2:ℝ)^(n+1) • z.val = (2:ℝ)^n • u.val := by
        rw [← hu,map_zero,← mul_smul,pow_succ]
        congr 1
        ring
      rw [he] at hz ⊢
      exact ih u hz
    · refine ⟨i,hi,?_⟩
      rw [← hu,weight_smul i hi,weight_map,ite_eq_left rfl,pow_succ]
      have hpow : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
      nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)
        (GasketBarycentric.nonneg u i), hpow]

/-- Every point outside the literal compact gasket lies beyond one of its two outer corners,
in the corresponding affine barycentric coordinate. -/
theorem exterior_weight (y : Space) (hy : y ∉ K) :
    ∃ j : Fin 3, j ≠ 0 ∧ 1 ≤ weight j y.val := by
  have hmem : y.val ∈ carrier := y.property
  obtain ⟨n,u,hu,he⟩ := mem_iUnion.mp hmem
  rw [← he]
  refine outer_weight_aux n ⟨u,hu⟩ (fun hc ↦ hy ?_)
  exact ⟨⟨y.val,he ▸ hc⟩,Subtype.ext rfl⟩

/-- The distance to one corner is bounded by the sum of the other barycentric weights. -/
theorem corner_distance_le (x : Compact) (j : Fin 3) :
    dist x.val (vertex j) ≤ 1-weight j x.val := by
  classical
  have hsum : (∑ i : Fin 3, weight i x.val • (vertex i-vertex j)) = x.val-vertex j := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,weighted_sum,← Finset.sum_smul,sum_weight,one_smul]
  calc
    _ = ‖∑ i : Fin 3, weight i x.val • (vertex i-vertex j)‖ := by rw [hsum,dist_eq_norm]
    _ ≤ ∑ i : Fin 3, ‖weight i x.val • (vertex i-vertex j)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, (if i = j then 0 else weight i x.val) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : i = j
      · subst i
        simp
      · rw [ite_eq_right h,norm_smul,Real.norm_of_nonneg (GasketBarycentric.nonneg x i),
          ← dist_eq_norm]
        exact mul_le_of_le_one_right (GasketBarycentric.nonneg x i) (vertex_dist i j)
    _ = 1-weight j x.val := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [ite_true,add_zero]
      have he : (∑ i ∈ Finset.univ.erase j, if i = j then 0 else weight i x.val) =
          ∑ i ∈ Finset.univ.erase j, weight i x.val := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ite_eq_right (Finset.ne_of_mem_erase hi)
      rw [he]
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 3))
        (fun i ↦ weight i x.val) (Finset.mem_univ j)
      rw [sum_weight] at h
      linarith

def outerCorner (i : Fin 3) : Space := ι (corner i)

/-- A crossing from the compact copy to its complement is long relative to one
of the two boundary-corner distances, in the original Euclidean metric. -/
theorem exterior_separation (x y : Space) (hx : x ∈ K) (hy : y ∉ K) :
    ∃ j : Fin 3, j ≠ 0 ∧ dist x (outerCorner j) ≤ 2*dist x y := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨j,hj,hyj⟩ := exterior_weight y hy
  refine ⟨j,hj,(corner_distance_le q j).trans ?_⟩
  have h := weight_diff j y.val q.val
  rw [dist_comm y.val q.val] at h
  have hA := le_abs_self (weight j y.val-weight j q.val)
  change 1-weight j q.val ≤ 2*dist q.val y.val
  linarith

end BCCK.GasketCompactBoundaryDistance
