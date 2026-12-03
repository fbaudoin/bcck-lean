module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Actual continuous radial cutoffs for strict path survival

The cutoff vanishes on a whole interior boundary collar, not only outside the
ball. It increases to the indicator of the OPEN ball and is uniformly bounded
by one. These facts distinguish strict survival from mere closed-ball occupancy.
-/

@[expose] public section
open Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace BCCK.BallSurvivalCutoff
variable {X : Type*} [MetricSpace X]

/-- Actual bounded continuous collar cutoff, with positive integer slope m+1. -/
def value (z : X) (R : ℝ) (m : ℕ) (v : X) : ℝ :=
  min 1 (max 0 (((m : ℝ) + 1) * (R - dist v z) - 1))

/-- Nonnegativity holds at every endpoint, with no radius restriction. -/
theorem nonneg (z : X) (R : ℝ) (m : ℕ) (v : X) : 0 ≤ value z R m v :=
  le_min zero_le_one (le_max_left _ _)

/-- Every cutoff is bounded by one. -/
theorem le_one (z : X) (R : ℝ) (m : ℕ) (v : X) : value z R m v ≤ 1 := min_le_left _ _

/-- The collar cutoff is genuinely continuous on the original metric state space. -/
theorem continuous (z : X) (R : ℝ) (m : ℕ) : Continuous (value z R m) := by
  unfold value
  fun_prop

/-- A sufficiently large positive radial margin makes the cutoff literally one. -/
theorem eq_one (z : X) (R : ℝ) (m : ℕ) (v : X)
    (h : 2 ≤ ((m : ℝ) + 1) * (R - dist v z)) : value z R m v = 1 := by
  apply min_eq_left
  exact (show 1 ≤ ((m : ℝ) + 1) * (R - dist v z) - 1 by linarith).trans
    (le_max_right _ _)

/-- The entire positive-width boundary collar has cutoff zero. -/
theorem eq_zero (z : X) (R : ℝ) (m : ℕ) (v : X)
    (h : R - 1 / ((m : ℝ) + 1) ≤ dist v z) : value z R m v = 0 := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hh := (le_div_iff₀ hm).mp
    (show R - dist v z ≤ 1 / ((m : ℝ) + 1) by linarith)
  have hzero : ((m : ℝ) + 1) * (R - dist v z) - 1 ≤ 0 := by nlinarith
  simp only [value, max_eq_left hzero, min_eq_right zero_le_one]

/-- Cutoffs increase with their integer slope, including every exterior endpoint. -/
theorem monotone (z : X) (R : ℝ) (v : X) : Monotone (fun m ↦ value z R m v) := by
  intro m n hmn
  by_cases hv : 0 ≤ R - dist v z
  · have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp only [value]
    have hadd : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith
    exact min_le_min le_rfl (max_le_max le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hadd hv) 1))
  · have hg : R ≤ dist v z := by linarith
    have hz (k : ℕ) : value z R k v = 0 := eq_zero z R k v (by
      have hh : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      linarith)
    change value z R m v ≤ value z R n v
    rw [hz m, hz n]

/-- Every strictly interior endpoint eventually has cutoff EXACTLY one. -/
theorem eventually_one (z : X) (R : ℝ) (v : X) (hv : dist v z < R) :
    ∀ᶠ m : ℕ in atTop, value z R m v = 1 := by
  have hg : 0 < R - dist v z := sub_pos.mpr hv
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (R - dist v z))
  filter_upwards [eventually_ge_atTop N] with m hm
  apply eq_one
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hlarge := (div_lt_iff₀ hg).mp hN
  nlinarith

/-- The actual cutoff as a bounded continuous observable for original cylinder transport. -/
def observable (z : X) (R : ℝ) (m : ℕ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (value z R m) (continuous z R m) 1
    (fun v ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (nonneg z R m v)]; exact le_one z R m v)

end BCCK.BallSurvivalCutoff
