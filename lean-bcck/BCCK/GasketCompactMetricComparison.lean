module
public import BCCK.GasketCornerPaths

/-! # Euclidean-proportional compact gasket paths -/

@[expose] public section
open Set Filter
open scoped NNReal Topology
noncomputable section

namespace BCCK.GasketCompactMetricComparison
open GasketCompactSet GasketAddresses GasketApproximatePaths GasketBarycentric GasketCornerPaths

local notation "L" => Metric.diam (compact : Set Plane)

def bound (x y : Compact) : ℝ≥0 := (16*L*dist x y).toNNReal

theorem bound_coe (x y : Compact) : (bound x y : ℝ) = 16*L*dist x y :=
  Real.coe_toNNReal _ (by positivity)

theorem dist_cells (i : Fin 3) (x y : Compact) :
    dist (cell i x) (cell i y) = (1/2)*dist x y := by
  change dist (GasketCompactSet.map i x.val) (GasketCompactSet.map i y.val) = (1/2)*dist x.val y.val
  unfold GasketCompactSet.map
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,add_sub_add_right_eq_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

theorem shared_corner (i j : Fin 3) : cell i (corner j) = cell j (corner i) := by
  apply Subtype.ext
  change (1/2:ℝ) • (vertex j + vertex i) = (1/2:ℝ) • (vertex i + vertex j)
  rw [add_comm (vertex j)]

private theorem symm_lipschitz {x y : Compact} (g : Path x y) (k : ℝ≥0)
    (hg : LipschitzWith k g) : LipschitzWith k g.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change dist (g (unitInterval.symm s)) (g (unitInterval.symm t)) ≤ k * dist s t
  have he : dist (unitInterval.symm s) (unitInterval.symm t) = dist s t := by
    change |(1-(s:ℝ))-(1-(t:ℝ))| = |(s:ℝ)-(t:ℝ)|
    rw [show (1-(s:ℝ))-(1-(t:ℝ)) = -((s:ℝ)-(t:ℝ)) by ring,abs_neg]
  rw [← he]
  exact hg.dist_le_mul _ _

private theorem deficit {i j : Fin 3} (hij : i ≠ j) (x y : Compact) :
    1-weight j x.val ≤ 4*dist (cell i x) (cell j y) := by
  have hy : 1/2 ≤ weight j (cell j y).val := child_own j y
  have hx : weight j (cell i x).val = weight j x.val / 2 := by
    change weight j (GasketCompactSet.map i x.val) = _
    rw [weight_map,ite_eq_right (Ne.symm hij),add_zero]
  have hh := weight_diff j (cell j y).val (cell i x).val
  change |weight j (cell j y).val-weight j (cell i x).val| ≤ 2*dist (cell j y) (cell i x) at hh
  rw [dist_comm (cell j y),hx] at hh
  have h' := le_abs_self (weight j (cell j y).val-weight j x.val/2)
  linarith

/-- Two distinct first cells can be joined through their literal common midpoint. -/
theorem cross_cells {i j : Fin 3} (hij : i ≠ j) (x y : Compact) :
    ∃ g : Path (cell i x) (cell j y), LipschitzWith (bound (cell i x) (cell j y)) g := by
  let u := cell i x
  let v := cell j y
  let e := (8*L*dist u v).toNNReal
  have he : (e:ℝ) = 8*L*dist u v := Real.coe_toNNReal _ (by positivity)
  obtain ⟨f,k,hf,hk⟩ := exists_corner_lipschitz x j
  obtain ⟨g,l,hg,hl⟩ := exists_corner_lipschitz y i
  let f' := f.map (lipschitz_cell i).continuous
  let g' := (g.symm.map (lipschitz_cell j).continuous).cast (shared_corner i j) rfl
  have hf' : LipschitzWith ((1/2:ℝ≥0)*k) f' := (lipschitz_cell i).comp hf
  have hg' : LipschitzWith ((1/2:ℝ≥0)*l) g' := (lipschitz_cell j).comp (symm_lipschitz g l hg)
  have hk' : (1/2:ℝ≥0)*k ≤ e := by
    change (((1/2:ℝ≥0)*k : ℝ≥0):ℝ) ≤ (e:ℝ)
    simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,he]
    have h := mul_le_mul_of_nonneg_left (deficit hij x y) (show 0 ≤ 4*L by positivity)
    change 4*L*(1-weight j x.val) ≤ 4*L*(4*dist u v) at h
    linarith
  have hl' : (1/2:ℝ≥0)*l ≤ e := by
    change (((1/2:ℝ≥0)*l : ℝ≥0):ℝ) ≤ (e:ℝ)
    simp only [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,he]
    have hd := deficit (Ne.symm hij) y x
    rw [dist_comm (cell j y)] at hd
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*L by positivity)
    change 4*L*(1-weight i y.val) ≤ 4*L*(4*dist u v) at h
    linarith
  have h := LipschitzPathConcat.trans e f' g' (hf'.weaken hk') (hg'.weaken hl')
  have h2 : 2*e = bound u v := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_ofNat,he,bound_coe]
    ring
  rw [h2] at h
  exact ⟨f'.trans g',h⟩

private theorem short_of_sep (n : ℕ) (x y : Compact)
    (hxy : L*(1/2:ℝ)^n < dist x y) :
    ∃ g : Path x y, LipschitzWith (bound x y) g := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero,mul_one] at hxy
    exact (hxy.not_ge (Metric.dist_le_diam_of_mem compact.isCompact.isBounded
      x.property y.property)).elim
  | succ n ih =>
    have hx : x = cell (label x) (tail x) := Subtype.ext (label_tail x).symm
    have hy : y = cell (label y) (tail y) := Subtype.ext (label_tail y).symm
    by_cases h : label x = label y
    · let i := label x
      have hy' : y = cell i (tail y) := by change y = cell (label x) (tail y); rwa [h]
      have hd : dist x y = (1/2)*dist (tail x) (tail y) := by
        conv_lhs => rw [hx,hy']
        exact dist_cells i _ _
      obtain ⟨g,hg⟩ := ih (tail x) (tail y) (by rw [hd,pow_succ] at hxy; linarith)
      let g' := (g.map (lipschitz_cell i).continuous).cast hx hy'
      have h' : LipschitzWith ((1/2:ℝ≥0)*bound (tail x) (tail y)) g' :=
        (lipschitz_cell i).comp hg
      have he : (1/2:ℝ≥0)*bound (tail x) (tail y) = bound x y := by
        apply NNReal.eq
        rw [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,bound_coe,bound_coe,hd]
        ring
      exact ⟨g',he ▸ h'⟩
    · obtain ⟨g,hg⟩ := cross_cells h (tail x) (tail y)
      refine ⟨g.cast hx hy,?_⟩
      have he : bound (cell (label x) (tail x)) (cell (label y) (tail y)) = bound x y := by
        rw [← hx,← hy]
      exact he ▸ hg

/-- Every compact pair has a path whose length is bounded by a fixed Euclidean multiple. -/
theorem exists_short (x y : Compact) : ∃ g : Path x y, LipschitzWith (bound x y) g := by
  by_cases he : x = y
  · subst y
    exact ⟨Path.refl x,(LipschitzWith.const x).weaken bot_le⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul L
  rw [mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (eventually_lt_nhds (dist_pos.mpr he))).exists
  exact short_of_sep n x y hn

end BCCK.GasketCompactMetricComparison
