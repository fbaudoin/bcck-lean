module
public import BCCK.DyadicGridPairs
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Floor approximations for the nonnegative dyadic clock -/

@[expose] public section
open scoped NNReal ENNReal Topology
noncomputable section

namespace BCCK.DyadicClockApproximation
open DyadicGridLaw

/-- The last point of the grid of level `n` at or before time `t`. -/
def index (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t : ℝ) * (2 : ℝ)^n⌋₊

theorem of_index (n : ℕ) (t : ℝ≥0) :
    (index n t : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n :=
  Nat.floor_le (by positivity)

theorem lt_index_add_one (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) * (2 : ℝ)^n < (index n t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem index_bound (L n : ℕ) {t : ℝ≥0} (ht : t ≤ L) :
    index n t ≤ L * 2^n := by
  exact_mod_cast (of_index n t).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t : ℝ) ≤ L) (by positivity))

theorem index_succ (n : ℕ) (t : ℝ≥0) :
    index (n+1) t = 2*index n t ∨ index (n+1) t = 2*index n t+1 := by
  have hl : 2*index n t ≤ index (n+1) t := by
    unfold index
    apply Nat.le_floor
    push_cast
    rw [pow_succ]
    change 2 * (index n t : ℝ) ≤ (t : ℝ) * ((2 : ℝ)^n * 2)
    nlinarith [of_index n t]
  have hu : index (n+1) t < 2*index n t+2 := by
    unfold index
    rw [Nat.floor_lt (by positivity)]
    push_cast
    rw [pow_succ]
    change (t : ℝ) * ((2 : ℝ)^n * 2) < 2 * (index n t : ℝ) + 2
    nlinarith [lt_index_add_one n t]
  omega

theorem coe_mesh (n : ℕ) : (mesh n : ℝ) = ((2 : ℝ)^n)⁻¹ := by
  simp [mesh, one_div, inv_pow]

theorem index_clock (n k : ℕ) : index n (clock n k) = k := by
  have hn : (2 : ℝ)^n ≠ 0 := by positivity
  unfold index clock
  push_cast
  rw [coe_mesh, mul_assoc, inv_mul_cancel₀ hn, mul_one, Nat.floor_natCast]

theorem index_clock_add (n k j : ℕ) : index (n+j) (clock n k) = 2^j*k := by
  rw [← clock_expand n k j, index_clock]

theorem index_mono (n : ℕ) : Monotone (index n) := by
  intro s t h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem index_near_mono (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (h : dist s t < mesh n) : index n t = index n s ∨ index n t = index n s + 1 := by
  have hn : 0 < (2 : ℝ)^n := by positivity
  have hrs : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hd : (t : ℝ) - (s : ℝ) < ((2 : ℝ)^n)⁻¹ := by
    change dist (s : ℝ) (t : ℝ) < (mesh n : ℝ) at h
    rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hrs), neg_sub, coe_mesh] at h
  have hmul := mul_lt_mul_of_pos_right hd hn
  rw [inv_mul_cancel₀ hn.ne', sub_mul] at hmul
  have hupper : index n t < index n s + 2 := by
    unfold index
    rw [Nat.floor_lt (by positivity)]
    push_cast
    change (t : ℝ) * (2 : ℝ)^n < (index n s : ℝ) + 2
    linarith [lt_index_add_one n s]
  have hlower := index_mono n hst
  omega

end BCCK.DyadicClockApproximation
