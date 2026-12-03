module
public import BCCK.GasketBarycentric
public import BCCK.GasketPathLength

/-! # Short actual paths from every compact point to a specified corner -/

@[expose] public section
open Set Filter
open scoped NNReal Topology
noncomputable section

namespace BCCK.GasketCornerPaths
open GasketCompactSet GasketAddresses GasketApproximatePaths GasketBarycentric

local notation "L" => Metric.diam (compact : Set Plane)
local notation "D" => Real.toNNReal L

def corner (j : Fin 3) : Compact := ⟨vertex j,GasketEdges.vertex_mem j⟩

theorem dist_vertex_le (x : Compact) (j : Fin 3) :
    dist x (corner j) ≤ 1-weight j x.val := by
  classical
  change dist x.val (vertex j) ≤ _
  rw [dist_eq_norm]
  have h : (∑ i : Fin 3, weight i x.val • (vertex i - vertex j)) = x.val - vertex j := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, weighted_sum, ← Finset.sum_smul, sum_weight, one_smul]
  rw [← h]
  let T := (Finset.univ : Finset (Fin 3)).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ _
  have hh := Finset.sum_erase_add (s := Finset.univ) (f := fun i ↦ weight i x.val) hj
  rw [sum_weight] at hh
  calc
    _ ≤ ∑ i : Fin 3, ‖weight i x.val • (vertex i - vertex j)‖ := norm_sum_le _ _
    _ = ∑ i ∈ T, ‖weight i x.val • (vertex i - vertex j)‖ := by
      rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun i ↦ ‖weight i x.val • (vertex i - vertex j)‖) hj]
      simp [T]
    _ ≤ ∑ i ∈ T, weight i x.val := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_of_nonneg (nonneg x i),← dist_eq_norm]
      exact mul_le_of_le_one_right (nonneg x i) (vertex_dist i j)
    _ = _ := by
      change (∑ i ∈ T, weight i x.val)+_ = _ at hh
      linarith

theorem cell_corner (j : Fin 3) : cell j (corner j) = corner j := by
  apply Subtype.ext
  change (1/2:ℝ) • (vertex j + vertex j) = vertex j
  module

theorem lipschitz_iterate (j : Fin 3) (n : ℕ) :
    LipschitzWith ((1/2:ℝ≥0)^n) ((cell j)^[n]) := by
  induction n with
  | zero => simpa only [pow_zero,Function.iterate_zero] using (LipschitzWith.id : LipschitzWith 1 (@id Compact))
  | succ n ih =>
    rw [pow_succ,Function.iterate_succ]
    exact ih.comp (lipschitz_cell j)

theorem iterate_val (j : Fin 3) (n : ℕ) (x : Compact) :
    (((cell j)^[n]) x).val = ((GasketCompactSet.map j)^[n]) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change GasketCompactSet.map j ((((cell j)^[n]) x).val) = _
    rw [ih]

theorem iterate_corner (j : Fin 3) (n : ℕ) :
    ((cell j)^[n]) (corner j) = corner j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,cell_corner]

private theorem half_power_near (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ n : ℕ, (1/2:ℝ)^(n+1) ≤ δ ∧ δ < (1/2:ℝ)^n := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have he : ∃ n : ℕ, (1/2:ℝ)^n ≤ δ :=
    ((h.eventually (eventually_lt_nhds hδ)).mono (fun _ hn ↦ hn.le)).exists
  let n := Nat.find he
  have hn : n ≠ 0 := by
    intro hz
    have hₙ := Nat.find_spec he
    change (1/2:ℝ)^n ≤ δ at hₙ
    rw [hz,pow_zero] at hₙ
    exact hδ₁.not_ge hₙ
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h₁ := Nat.find_spec he
  change (1/2:ℝ)^n ≤ δ at h₁
  refine ⟨m,?_ ,lt_of_not_ge ?_⟩
  · rwa [hm] at h₁
  · apply Nat.find_min he
    change m < n
    omega

/-- The original near-corner cell allows a path with speed bounded by its barycentric deficit. -/
theorem exists_corner_lipschitz (x : Compact) (j : Fin 3) :
    ∃ g : Path x (corner j), ∃ K : ℝ≥0,
      LipschitzWith K g ∧ (K:ℝ) ≤ 4*L*(1-weight j x.val) := by
  let δ := 1-weight j x.val
  have hδ : 0 ≤ δ := sub_nonneg.mpr (le_one x j)
  have hD : (D:ℝ) = L := Real.coe_toNNReal _ Metric.diam_nonneg
  by_cases hz : δ = 0
  · have h := dist_vertex_le x j
    change dist x (corner j) ≤ δ at h
    have hx := dist_le_zero.mp (h.trans_eq hz)
    subst x
    refine ⟨Path.refl _,0,?_ ,?_⟩
    · exact LipschitzWith.const _
    · positivity
  by_cases hlarge : 1 ≤ δ
  · refine ⟨GasketPathLength.between x (corner j),2*D,
      GasketPathLength.between_lipschitz _ _,?_⟩
    rw [NNReal.coe_mul,NNReal.coe_ofNat,hD]
    change 2*L ≤ 4*L*δ
    nlinarith [Metric.diam_nonneg (s := (compact : Set Plane))]
  obtain ⟨n,hn,hδn⟩ := half_power_near δ (lt_of_le_of_ne hδ (Ne.symm hz)) (lt_of_not_ge hlarge)
  obtain ⟨z,hz⟩ := near_vertex j n x (by dsimp only [δ] at hδn; linarith)
  have he : x = ((cell j)^[n]) z := Subtype.ext (by rw [iterate_val,hz])
  let g := (GasketPathLength.between z (corner j)).map (lipschitz_iterate j n).continuous
  let K := ((1/2:ℝ≥0)^n)*(2*D)
  have hg : LipschitzWith K g := (lipschitz_iterate j n).comp
    (GasketPathLength.between_lipschitz _ _)
  refine ⟨g.cast he (iterate_corner j n).symm,K,hg,?_⟩
  change ((((1/2:ℝ≥0)^n)*(2*D):ℝ≥0):ℝ) ≤ 4*L*δ
  simp only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,hD]
  have hh := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (Metric.diam_nonneg (s := (compact : Set Plane))))
  rw [pow_succ] at hh
  linarith

end BCCK.GasketCornerPaths
