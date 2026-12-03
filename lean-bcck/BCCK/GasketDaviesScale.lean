module
public import BCCK.GasketDimensions

/-! # Exact dyadic optimization of the weighted heat estimate -/

@[expose] public section
noncomputable section

namespace BCCK.GasketDaviesScale
open GasketDimensions

/-- At a genuine integer space scale, the travel term absorbs the time loss. -/
theorem optimize (θ ω : ℝ) (hθ : 0 < θ) (hω : 0 < ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ D t : ℝ, 0 < D → 0 < t → ∃ n : ℤ,
      ω*t/((2:ℝ)^n)^walk - θ*D/(2*(2:ℝ)^n) ≤
        -c*(D^walk/t)^(1/(walk-1)) := by
  have hdw : 1 < walk := (by norm_num : (1:ℝ) < 2).trans_le two_le_walk
  have hp : 0 < walk-1 := sub_pos.mpr hdw
  let k := (θ/(4*ω))^(1/(walk-1))
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨θ*k/8,by positivity,fun D t hD ht ↦ ?_⟩
  let a := 4*ω*t/(θ*D)
  let q := a^(1/(walk-1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos ha _
  obtain ⟨n,hn⟩ := exists_mem_Ioc_zpow (x := q) (y := (2:ℝ)) hq (by norm_num)
  refine ⟨n+1,?_⟩
  let r := (2:ℝ)^(n+1)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hqr : q ≤ r := hn.2
  have hrq : r < 2*q := by
    change (2:ℝ)^(n+1) < 2*q
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]
    exact mul_lt_mul_of_pos_left hn.1 two_pos
  have hpower : a ≤ r^(walk-1) := by
    have hq' : q^(walk-1) = a := by
      dsimp [q]
      rw [← Real.rpow_mul ha.le,one_div,mul_comm, mul_inv_cancel₀ hp.ne',Real.rpow_one]
    rw [← hq']
    exact Real.rpow_le_rpow hq.le hqr hp.le
  have hscale : ω*t/r^walk ≤ θ*D/(4*r) := by
    have he : r^walk = r^(walk-1)*r := by
      calc
        r^walk = r^((walk-1)+1) := by rw [sub_add_cancel]
        _ = _ := by rw [Real.rpow_add hr,Real.rpow_one]
    have h := (div_le_iff₀ (mul_pos hθ hD)).mp hpower
    rw [he,div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hr _) hr) (mul_pos (by norm_num) hr)]
    nlinarith only [mul_le_mul_of_nonneg_right h hr.le]
  have hroot : D/q = k*(D^walk/t)^(1/(walk-1)) := by
    apply Real.log_injOn_pos (div_pos hD hq)
      (mul_pos hk (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hD _) ht) _))
    rw [Real.log_div hD.ne' hq.ne',Real.log_mul hk.ne' (Real.rpow_pos_of_pos
      (div_pos (Real.rpow_pos_of_pos hD _) ht) _).ne']
    dsimp [q,k,a]
    rw [Real.log_rpow ha,Real.log_rpow (div_pos hθ (by positivity)),Real.log_rpow (by positivity : 0 < D ^ walk / t)]
    rw [Real.log_div (by positivity : 4*ω*t ≠ 0) (by positivity : θ*D ≠ 0),
      Real.log_div hθ.ne' (by positivity : 4*ω ≠ 0),
      Real.log_div (Real.rpow_pos_of_pos hD _).ne' ht.ne',
      Real.log_mul (by positivity : 4*ω ≠ 0) ht.ne',
      Real.log_mul hθ.ne' hD.ne', Real.log_rpow hD]
    field_simp [hp.ne']
    ring
  have hc : (θ*k/8)*(D^walk/t)^(1/(walk-1)) ≤ θ*D/(4*r) := by
    have hl : D/(2*q) ≤ D/r := div_le_div_of_nonneg_left hD.le hr hrq.le
    have he : D/(2*q) = k*(D^walk/t)^(1/(walk-1))/2 := by
      rw [← hroot]
      field_simp [hq.ne']
    rw [he] at hl
    have h := mul_le_mul_of_nonneg_left hl (div_nonneg hθ.le (by norm_num : (0:ℝ) ≤ 4))
    calc
      _ = (θ/4)*(k*(D^walk/t)^(1/(walk-1))/2) := by ring
      _ ≤ (θ/4)*(D/r) := h
      _ = _ := by ring
  change ω*t/r^walk - θ*D/(2*r) ≤ _
  have h2 : θ*D/(2*r) = 2*(θ*D/(4*r)) := by field_simp [hr.ne']; ring
  rw [h2]
  linarith

end BCCK.GasketDaviesScale
