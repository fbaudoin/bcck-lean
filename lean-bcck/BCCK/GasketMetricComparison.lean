module
public import BCCK.GasketCompactMetricComparison
public import BCCK.GasketIntrinsicMetric

/-! # Exact bi-Lipschitz comparison for the intrinsic metric of the actual gasket -/

@[expose] public section
open Set
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketMetricComparison
open GasketCompactSet GasketAddresses GasketDilationSpace GasketInfinitePaths

local notation "L" => Metric.diam (compact : Set Plane)

private theorem compact_half_power {x : Plane} (hx : x ∈ (compact : Set Plane)) (k : ℕ) :
    ((1/2:ℝ)^k) • x ∈ (compact : Set Plane) := by
  induction k with
  | zero => simpa only [pow_zero,one_smul] using hx
  | succ k ih =>
    rw [pow_succ',mul_smul]
    exact half_mem_compact ih

/-- The one-sided dilated compact copies are genuine nested subsets. -/
theorem enlarge (m n : ℕ) (hmn : m ≤ n) (x : Compact) :
    ∃ y : Compact, dilation (n:ℤ) (inclusion y) = dilation (m:ℤ) (inclusion x) := by
  let k := n-m
  let y : Compact := ⟨((1/2:ℝ)^k) • x.val,compact_half_power x.property k⟩
  refine ⟨y,Subtype.ext ?_⟩
  change ((2:ℝ)^(n:ℤ)) • (((1/2:ℝ)^k) • x.val) = ((2:ℝ)^(m:ℤ)) • x.val
  have hn : (n:ℤ) = (m:ℤ)+(k:ℤ) := by
    exact_mod_cast (by omega : n = m+k)
  rw [← mul_smul, hn, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc]
  simp only [zpow_natCast,one_div,inv_pow]
  rw [mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)),mul_one]

theorem common_level (x y : Space) :
    ∃ (m : ℕ) (u v : Compact),
      dilation (m:ℤ) (inclusion u) = x ∧ dilation (m:ℤ) (inclusion v) = y := by
  obtain ⟨i,u,hu⟩ := exists_cell x
  obtain ⟨j,v,hv⟩ := exists_cell y
  obtain ⟨u',hu'⟩ := enlarge i (max i j) (le_max_left _ _) u
  obtain ⟨v',hv'⟩ := enlarge j (max i j) (le_max_right _ _) v
  exact ⟨max i j,u',v',hu'.trans hu,hv'.trans hv⟩

/-- Every lifted pair has an actual curve with Euclidean-proportional speed. -/
theorem short_path (x y : Space) :
    ∃ g : Path x y, LipschitzWith ((16*L*dist x y).toNNReal) g := by
  obtain ⟨m,u,v,hu,hv⟩ := common_level x y
  obtain ⟨g,hg⟩ := GasketCompactMetricComparison.exists_short u v
  let F := fun z : Compact ↦ dilation (m:ℤ) (inclusion z)
  have hf := (lipschitz_dilation (m:ℤ)).comp lipschitz_inclusion
  let p := (g.map hf.continuous).cast hu.symm hv.symm
  have h : LipschitzWith (Real.toNNReal ((2:ℝ)^(m:ℤ))*1*
      GasketCompactMetricComparison.bound u v) p := hf.comp hg
  have he : dist x y = (2:ℝ)^(m:ℤ) * dist u v := by
    conv_lhs => rw [← hu, ← hv]
    exact dist_dilation (m:ℤ) (inclusion u) (inclusion v)
  have h' : (Real.toNNReal ((2:ℝ)^(m:ℤ))*1*GasketCompactMetricComparison.bound u v) =
      (16*L*dist x y).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_one,
      Real.coe_toNNReal _ (zpow_nonneg (by norm_num) _),
      GasketCompactMetricComparison.bound_coe,Real.coe_toNNReal _ (by positivity),he]
    ring
  exact ⟨p,h' ▸ h⟩

/-- The actual continuous-path infimum has the global Euclidean upper estimate. -/
theorem intrinsic_le (x y : Space) : GasketIntrinsicMetric.distance x y ≤ 16*L*dist x y := by
  obtain ⟨g,hg⟩ := short_path x y
  have h := hg.lipschitzOnWith.comp_eVariationOn_le
    (g := (id : unitInterval → unitInterval)) (s := univ) (mapsTo_univ _ _)
  rw [GasketPathLength.variation_identity,mul_one] at h
  have hv : GasketPathDilation.intrinsicEDist x y ≤ (↑((16*L*dist x y).toNNReal) : ℝ≥0∞) :=
    (iInf_le (fun p : Path x y ↦ GasketPathDilation.length p) g).trans h
  have he := ENNReal.toReal_mono ENNReal.coe_ne_top hv
  simpa only [GasketIntrinsicMetric.distance,ENNReal.coe_toReal,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 16*L*dist x y)] using he

/-- The original shortest-path metric and Euclidean metric are globally comparable. -/
theorem comparable : ∃ C : ℝ, 0 < C ∧ ∀ x y : Space,
    dist x y ≤ GasketIntrinsicMetric.distance x y ∧
      GasketIntrinsicMetric.distance x y ≤ C*dist x y := by
  refine ⟨max 1 (16*L),zero_lt_one.trans_le (le_max_left _ _),fun x y ↦ ⟨
    GasketIntrinsicMetric.euclidean_le x y,(intrinsic_le x y).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

end BCCK.GasketMetricComparison
