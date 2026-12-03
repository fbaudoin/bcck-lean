module
public import BCCK.GasketAddresses

/-! # Actual barycentric coordinates and corner masses of the Euclidean gasket -/

@[expose] public section
open Filter hiding map
open Set
open scoped Topology
noncomputable section

namespace BCCK.GasketBarycentric
open GasketCompactSet GasketAddresses

/-- The literal affine barycentric coordinates of the three original vertices. -/
def weight (i : Fin 3) (x : Plane) : ℝ :=
  ![1-x 0-x 1/Real.sqrt 3, x 0-x 1/Real.sqrt 3, 2*x 1/Real.sqrt 3] i

private theorem sqrtThree_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem continuous_weight (i : Fin 3) : Continuous (weight i) := by
  fin_cases i
  · change Continuous (fun x : Plane ↦ 1-x 0-x 1/Real.sqrt 3)
    fun_prop
  · change Continuous (fun x : Plane ↦ x 0-x 1/Real.sqrt 3)
    fun_prop
  · change Continuous (fun x : Plane ↦ 2*x 1/Real.sqrt 3)
    fun_prop

theorem sum_weight (x : Plane) : ∑ i : Fin 3, weight i x = 1 := by
  rw [Fin.sum_univ_three]
  change (1-x 0-x 1/Real.sqrt 3)+(x 0-x 1/Real.sqrt 3)+2*x 1/Real.sqrt 3 = 1
  ring

theorem weight_vertex (i j : Fin 3) : weight i (vertex j) = if i = j then 1 else 0 := by
  have h : Real.sqrt 3 ≠ 0 := sqrtThree_pos.ne'
  fin_cases i <;> fin_cases j <;> norm_num [weight, vertex] <;> field_simp <;> ring

theorem weight_map (i j : Fin 3) (x : Plane) :
    weight i (map j x) = (weight i x + (if i = j then 1 else 0))/2 := by
  rw [← weight_vertex]
  let v := vertex j
  let z := map j x
  have h (k : Fin 2) : z k = (x k+v k)/2 := by
    change ((1/2:ℝ) • (x+v)) k = _
    rw [PiLp.smul_apply, PiLp.add_apply,smul_eq_mul]
    ring
  fin_cases i
  · change 1-z 0-z 1/Real.sqrt 3 =
      ((1-x 0-x 1/Real.sqrt 3)+(1-v 0-v 1/Real.sqrt 3))/2
    rw [h,h]
    ring
  · change z 0-z 1/Real.sqrt 3 = ((x 0-x 1/Real.sqrt 3)+(v 0-v 1/Real.sqrt 3))/2
    rw [h,h]
    ring
  · change 2*z 1/Real.sqrt 3 = (2*x 1/Real.sqrt 3+2*v 1/Real.sqrt 3)/2
    rw [h]
    ring

private theorem word_nonneg (a : ℕ → Fin 3) (n : ℕ) (x : Plane)
    (hx : ∀ i, 0 ≤ weight i x) : ∀ i, 0 ≤ weight i (word a n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    simp only [word, Function.comp_apply]
    apply ih
    intro i
    rw [weight_map]
    split <;> linarith [hx i]

/-- Every compact point lies in the closed triangle of actual source vertices. -/
theorem nonneg (x : Compact) (i : Fin 3) : 0 ≤ weight i x.val := by
  have ht := ((continuous_weight i).comp continuous_subtype_val).continuousAt.tendsto.comp
    (vertex_tendsto x)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro n
  exact word_nonneg (address x) n (vertex 0)
    (fun i ↦ by rw [weight_vertex]; split <;> norm_num) i

theorem le_one (x : Compact) (i : Fin 3) : weight i x.val ≤ 1 := by
  rw [← sum_weight x.val]
  exact Finset.single_le_sum (f := fun j ↦ weight j x.val) (fun j _ ↦ nonneg x j) (Finset.mem_univ i)

theorem child_own (i : Fin 3) (x : Compact) : 1/2 ≤ weight i (map i x.val) := by
  rw [weight_map, ite_eq_left rfl]
  linarith [nonneg x i]

theorem child_other {i j : Fin 3} (hij : i ≠ j) (x : Compact) :
    weight i (map j x.val) ≤ 1/2 := by
  rw [weight_map, ite_eq_right hij]
  linarith [le_one x i]

/-- The closed corner cylinders are the original repeated affine maps. -/
theorem near_vertex (j : Fin 3) (n : ℕ) (x : Compact)
    (h : 1-(1/2:ℝ)^n < weight j x.val) :
    ∃ z : Compact, (map j)^[n] z.val = x.val := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨i,w,hw⟩ := decompose x
    have hi : i = j := by
      by_contra hi
      have hsmall : (1/2:ℝ)^(n+1) ≤ 1/2 := by
        rw [pow_succ]
        have hh : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      rw [← hw] at h
      linarith [child_other (Ne.symm hi) w]
    subst i
    rw [← hw, weight_map, ite_eq_left rfl, pow_succ] at h
    obtain ⟨z,hz⟩ := ih w (by linarith)
    exact ⟨z,by rw [Function.iterate_succ_apply',hz,hw]⟩

theorem weighted_sum (x : Plane) : (∑ i : Fin 3, weight i x • vertex i) = x := by
  have h : Real.sqrt 3 ≠ 0 := sqrtThree_pos.ne'
  ext j
  fin_cases j <;>
    norm_num [Fin.sum_univ_three, weight, vertex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp; ring

theorem vertex_dist (i j : Fin 3) : dist (vertex i) (vertex j) ≤ 1 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, vertex, PiLp.sub_apply] <;> nlinarith

theorem weight_diff (i : Fin 3) (x y : Plane) :
    |weight i x - weight i y| ≤ 2 * dist x y := by
  have h₀ : |x 0-y 0| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le x y 0
  have h₁ : |x 1-y 1| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact PiLp.dist_apply_le x y 1
  have h := show 1 ≤ Real.sqrt 3 by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have hd : |x 1-y 1| / Real.sqrt 3 ≤ dist x y :=
    (div_le_self (abs_nonneg _) h).trans h₁
  have hq : |(x 1-y 1)/Real.sqrt 3| ≤ dist x y := by
    rw [abs_div,abs_of_pos sqrtThree_pos]
    exact hd
  fin_cases i
  · change |(1-x 0-x 1/Real.sqrt 3)-(1-y 0-y 1/Real.sqrt 3)| ≤ _
    rw [show (1-x 0-x 1/Real.sqrt 3)-(1-y 0-y 1/Real.sqrt 3) =
      -((x 0-y 0)+(x 1-y 1)/Real.sqrt 3) by ring,abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  · change |(x 0-x 1/Real.sqrt 3)-(y 0-y 1/Real.sqrt 3)| ≤ _
    rw [show (x 0-x 1/Real.sqrt 3)-(y 0-y 1/Real.sqrt 3) =
      (x 0-y 0)-(x 1-y 1)/Real.sqrt 3 by ring]
    exact (abs_sub _ _).trans (by linarith)
  · change |2*x 1/Real.sqrt 3-2*y 1/Real.sqrt 3| ≤ _
    rw [show 2*x 1/Real.sqrt 3-2*y 1/Real.sqrt 3 =
      2*((x 1-y 1)/Real.sqrt 3) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith

end BCCK.GasketBarycentric
