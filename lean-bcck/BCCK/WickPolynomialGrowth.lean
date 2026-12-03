module
public import PAM.WickPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Genuine polynomial growth of literal normalized Wick coefficients

The exact finite coefficient formula gives an actual degree-n polynomial
bound, including arbitrary variance and degree zero. No exponential envelope
or assumed Gaussian moment replaces this polynomial-growth statement.
-/

@[expose] public section
open scoped BigOperators ContDiff
noncomputable section
namespace BCCK.WickPolynomialGrowth

/-- Explicit finite absolute coefficient constant, independent of the scalar argument. -/
def constant (v : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ PAM.WickPolynomial.indices n,
    (p.1.factorial : ℝ)⁻¹ * ‖(-v / 2) ^ p.2 / (p.2.factorial : ℝ)‖

/-- The literal normalized Wick polynomial has actual degree-n polynomial growth. -/
theorem norm_coefficient_le (v x : ℝ) (n : ℕ) :
    ‖PAM.WickPolynomial.coefficient x v n‖ ≤ constant v n * (1 + ‖x‖) ^ n := by
  unfold PAM.WickPolynomial.coefficient
  calc
    _ ≤ ∑ p ∈ PAM.WickPolynomial.indices n, ‖PAM.WickPolynomial.term x v p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ PAM.WickPolynomial.indices n,
        ((p.1.factorial : ℝ)⁻¹ * ‖(-v / 2) ^ p.2 / (p.2.factorial : ℝ)‖) *
          (1 + ‖x‖) ^ n := by
      apply Finset.sum_le_sum
      intro p hp
      have hm : p.1 ≤ n := by
        have h := (PAM.WickPolynomial.mem_indices n p).mp hp
        omega
      have hx : ‖x‖ ^ p.1 ≤ (1 + ‖x‖) ^ n :=
        (pow_le_pow_left₀ (norm_nonneg x) (by linarith) p.1).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hm)
      rw [PAM.WickPolynomial.term, norm_mul, norm_div, norm_pow, Real.norm_natCast]
      calc
        _ ≤ ((1 + ‖x‖) ^ n / (p.1.factorial : ℝ)) *
            ‖(-v / 2) ^ p.2 / (p.2.factorial : ℝ)‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- The literal finite normalized coefficient is an ordinary C-infinity scalar function. -/
theorem contDiff_coefficient (v : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ PAM.WickPolynomial.coefficient x v n) := by
  unfold PAM.WickPolynomial.coefficient PAM.WickPolynomial.term
  fun_prop

end BCCK.WickPolynomialGrowth
