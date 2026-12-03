module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Absorbing the successive essential suprema in the local Harnack argument -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace BCCK.HarnackAbsorption

/-- A geometric loss from shrinking the spatial averaging balls is absorbed
by a sufficiently strong fixed oscillation contraction. -/
theorem bound (M : ℕ → ℝ) (A B θ L : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hprod : θ*B < 1)
    (hcap : ∀ n, M n ≤ L) (hstep : ∀ n, M n ≤ A*B^n + θ*M (n+1)) :
    M 0 ≤ A/(1-θ*B) := by
  let C := A/(1-θ*B)
  let N := fun n : ℕ ↦ M n-C*B^n
  have hC₀ : 0 ≤ C := div_nonneg hA (sub_pos.mpr hprod).le
  have hCe : C*(1-θ*B) = A :=
    div_mul_cancel₀ A (sub_pos.mpr hprod).ne'
  have hN (n : ℕ) : N n ≤ θ*N (n+1) := by
    dsimp only [N]
    rw [pow_succ]
    have h := hstep n
    have hC := congrArg (· * B^n) hCe
    linarith [show θ*(M (n+1)-C*(B^n*B)) =
      θ*M (n+1) - (C*θ*B)*B^n by ring,
      show C*(1-θ*B)*B^n = C*B^n - (C*θ*B)*B^n by ring]
  have hpow (n : ℕ) : N 0 ≤ θ^n * N n := by
    induction n with
    | zero => rw [pow_zero,one_mul]
    | succ n ih =>
      apply ih.trans
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hN n) (pow_nonneg hθ _)
  have hle : N 0 ≤ 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ θ^n*L) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ₁).mul_const L
    apply ge_of_tendsto hlim
    exact Eventually.of_forall (fun n ↦ (hpow n).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg hC₀ (pow_nonneg hB _))).trans (hcap n)) (pow_nonneg hθ _)))
  change M 0 ≤ C
  simpa only [N,pow_zero,mul_one,sub_nonpos] using hle

end BCCK.HarnackAbsorption
