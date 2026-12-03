module
public import BCCK.GasketDyadicArithmetic
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Matching dyadic distance and heat scales for the sharp exponent -/

@[expose] public section
noncomputable section

namespace BCCK.GasketSharpScale
open GasketDimensions GasketLocalResistance GasketDyadicArithmetic

/-- For nearby distinct points a single dyadic radius and a number of parent levels
produce the literal resistance power and a walk-time upper bound. -/
theorem scales (t D : ℝ) (ht : 0 < t) (hD : 0 < D) (hnear : D ≤ t^(1/walk)) :
    ∃ (m : ℤ) (k : ℕ), D ≤ (2:ℝ)^m ∧ (5:ℝ)^(m+(k:ℤ)) ≤ 5*t ∧
      (3/5:ℝ)^k ≤ (2:ℝ)^resistanceExponent * D^resistanceExponent *
        t^(-(resistanceExponent/walk)) := by
  let s := t^(1/walk)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  obtain ⟨l,hl⟩ := exists_mem_Ioc_zpow (x := D) (y := (2:ℝ)) hD (by norm_num)
  obtain ⟨n,hn⟩ := exists_mem_Ioc_zpow (x := s) (y := (2:ℝ)) hs (by norm_num)
  let m := l+1
  let N := n+1
  have hm : D ≤ (2:ℝ)^m := hl.2
  have hN : s ≤ (2:ℝ)^N := hn.2
  have hmlt : (2:ℝ)^m ≤ 2*D := by
    change (2:ℝ)^(l+1) ≤ _
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left hl.1.le two_pos.le
  have hNl : (2:ℝ)^N ≤ 2*s := by
    change (2:ℝ)^(n+1) ≤ _
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left hn.1.le two_pos.le
  have hmn : m ≤ N := by
    by_contra! h
    have hle : N ≤ l := by omega
    have htD : (2:ℝ)^N < D :=
      (zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2) hle).trans_lt hl.1
    exact (not_lt_of_ge (hnear.trans hN)) htD
  let k := (N-m).toNat
  have hmk : m+(k:ℤ) = N := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hmn)]
    omega
  refine ⟨m,k,hm,?_,?_⟩
  · rw [hmk,← scale_walk]
    have hSc := Real.rpow_le_rpow (zpow_pos (by norm_num : (0:ℝ)<2) N).le
      hNl positive_walk.le
    rw [Real.mul_rpow two_pos.le hs.le] at hSc
    have hb : (2:ℝ)^walk = 5 := by simpa only [zpow_one] using scale_walk (1:ℤ)
    have ht' : s^walk = t := by
      dsimp [s]
      rw [← Real.rpow_mul ht.le,one_div,mul_comm,mul_inv_cancel₀ positive_walk.ne',Real.rpow_one]
    rwa [hb,ht'] at hSc
  · have hr : 0 < resistanceExponent := resistanceExponent_pos
    have hu : (0:ℝ) < (2:ℝ)^N := zpow_pos (by norm_num) _
    have hl' : (0:ℝ) ≤ (2:ℝ)^m := (zpow_pos (by norm_num) _).le
    have hq : (2:ℝ)^m / (2:ℝ)^N ≤ (2*D)/s :=
      div_le_div_of_nonneg_right hmlt hu.le |>.trans
        (div_le_div_of_nonneg_left (by positivity) hs hN)
    have he : (3/5:ℝ)^k = (((2:ℝ)^m)/((2:ℝ)^N))^resistanceExponent := by
      rw [← zpow_sub₀ (by norm_num : (2:ℝ)≠0),scale_resistance]
      have h : m-N = -(k:ℤ) := by omega
      rw [h,zpow_neg,zpow_natCast,← inv_pow]
      norm_num
    rw [he]
    have h := Real.rpow_le_rpow (div_nonneg hl' hu.le) hq hr.le
    rw [Real.div_rpow (by positivity) hs.le, Real.mul_rpow two_pos.le hD.le] at h
    have htime : s^resistanceExponent = t^(resistanceExponent/walk) := by
      dsimp [s]
      rw [← Real.rpow_mul ht.le]
      congr 1
      ring
    rw [htime] at h
    rw [Real.rpow_neg ht.le,← div_eq_mul_inv]
    exact h

end BCCK.GasketSharpScale
