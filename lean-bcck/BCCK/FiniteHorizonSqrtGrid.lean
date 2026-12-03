module

public import Mathlib.Analysis.Real.Sqrt

/-! # A locally contracting deterministic grid for finite-horizon Volterra bounds -/

@[expose] public section
open scoped NNReal
noncomputable section

namespace BCCK.FiniteHorizonSqrtGrid

/-- Square-root growth gives unbounded horizons with controlled products of
an interval length and its right endpoint. -/
def time (c : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ⟨(c:ℝ) * Real.sqrt n, mul_nonneg c.coe_nonneg (Real.sqrt_nonneg _)⟩

@[simp] theorem time_zero (c : ℝ≥0) : time c 0 = 0 := by
  apply Subtype.ext
  simp [time]

theorem time_mono (c : ℝ≥0) : Monotone (time c) := by
  intro m n h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast h)) c.coe_nonneg

theorem exists_time_gt (c : ℝ≥0) (hc : 0 < c) (t : ℝ≥0) :
    ∃ n, t < time c n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (((t:ℝ)/c)^2)
  have h : (t:ℝ)/c < Real.sqrt n := by
    rw [← Real.sqrt_sq (div_nonneg t.coe_nonneg c.coe_nonneg)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn
  refine ⟨n, ?_⟩
  change (t:ℝ) < (c:ℝ) * Real.sqrt n
  rw [mul_comm]
  exact (div_lt_iff₀ (show (0:ℝ) < c from hc)).mp h

theorem length_le (c : ℝ≥0) (n : ℕ) :
    (time c (n+1):ℝ) - time c n ≤ c := by
  have h₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h₁ : (0:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  have h : Real.sqrt (n+1:ℕ) ≤ Real.sqrt n + 1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) zero_le_one)).mp
    rw [Real.sq_sqrt h₁]
    push_cast
    nlinarith [Real.sq_sqrt h₀, Real.sqrt_nonneg (n:ℝ)]
  change (c:ℝ)*Real.sqrt (n+1:ℕ) - c*Real.sqrt n ≤ c
  have hmul := mul_le_mul_of_nonneg_left h c.coe_nonneg
  linarith

theorem length_mul_endpoint_le (c : ℝ≥0) (n : ℕ) :
    ((time c (n+1):ℝ) - time c n) * time c (n+1) ≤ (c:ℝ)^2 := by
  have h₀ : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have h₁ : (0:ℝ) ≤ ((n+1:ℕ):ℝ) := Nat.cast_nonneg _
  have hs : Real.sqrt n ≤ Real.sqrt (n+1:ℕ) := Real.sqrt_le_sqrt (by exact_mod_cast n.le_succ)
  have hh : (Real.sqrt (n+1:ℕ) - Real.sqrt n) * Real.sqrt (n+1:ℕ) ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (n:ℝ))
    rw [← sq, Real.sq_sqrt h₀] at hp
    have hs₁ := Real.sq_sqrt h₁
    push_cast at hs₁ hp ⊢
    nlinarith
  change ((c:ℝ)*Real.sqrt (n+1:ℕ) - c*Real.sqrt n)*(c*Real.sqrt (n+1:ℕ)) ≤ (c:ℝ)^2
  calc
    _ = (c:ℝ)^2 * ((Real.sqrt (n+1:ℕ) - Real.sqrt n) * Real.sqrt (n+1:ℕ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (sq_nonneg (c:ℝ))).trans_eq (mul_one _)

end BCCK.FiniteHorizonSqrtGrid
