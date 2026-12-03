module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Explicit variance-scaled Wick polynomials and their generating series

The coefficient of degree `n` in `exp (r*x-r²*v/2)` is the finite sum over
`m+2*k=n`. The generating series and a geometric envelope are proved directly
from the absolutely convergent double exponential series. No Gaussian law or
Wiener-chaos identification is assumed here.
-/

@[expose] public section

open scoped BigOperators Topology

noncomputable section

namespace PAM.WickPolynomial

/-- The finite pairs of linear and quadratic exponential degrees with total degree `n`. -/
def indices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p ↦ p.1 + 2 * p.2 = n)

/-- These are exactly all nonnegative solutions of the weighted-degree equation. -/
theorem mem_indices (n : ℕ) (p : ℕ × ℕ) : p ∈ indices n ↔ p.1 + 2 * p.2 = n := by
  rw [indices, Finset.mem_filter, Finset.mem_product]
  simp only [Finset.mem_range]
  omega

/-- A literal coefficient of the product of the two exponential power series. -/
def term (x v : ℝ) (p : ℕ × ℕ) : ℝ :=
  (x ^ p.1 / p.1.factorial) * ((-v / 2) ^ p.2 / p.2.factorial)

/-- The normalized variance-scaled Wick polynomial, including `v=0`. -/
def coefficient (x v : ℝ) (n : ℕ) : ℝ := ∑ p ∈ indices n, term x v p

/-- Zeroth order is the literal scalar one. -/
theorem coefficient_zero (x v : ℝ) : coefficient x v 0 = 1 := by
  have h : indices 0 = {(0, 0)} := by
    ext ⟨m, k⟩
    simp only [mem_indices, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [coefficient, h, Finset.sum_singleton]
  simp [term]

/-- First order is the literal Gaussian variable. -/
theorem coefficient_one (x v : ℝ) : coefficient x v 1 = x := by
  have h : indices 1 = {(1, 0)} := by
    ext ⟨m, k⟩
    simp only [mem_indices, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [coefficient, h, Finset.sum_singleton]
  simp [term]

/-- Second order retains the required variance subtraction and factorial normalization. -/
theorem coefficient_two (x v : ℝ) : coefficient x v 2 = (x ^ 2 - v) / 2 := by
  have h : indices 2 = {(2, 0), (0, 1)} := by
    ext ⟨m, k⟩
    simp only [mem_indices, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [coefficient, h]
  norm_num [term]
  ring

/-- The scalar exponential series in the pinned library's real normalization. -/
theorem hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Absolute convergence of the actual two-index exponential series. -/
theorem summable_norm_term (x v : ℝ) : Summable (fun p : ℕ × ℕ ↦ ‖term x v p‖) := by
  have h (a : ℝ) : Summable (fun n : ℕ ↦ ‖a ^ n / (n.factorial : ℝ)‖) := by
    simpa only [norm_div, norm_pow, Real.norm_eq_abs, Nat.abs_cast] using
      (hasSum_exp |a|).summable
  exact (h x).mul_norm (h (-v / 2))

/-- The double series sums to the compensated scalar exponential. -/
theorem hasSum_term (x v : ℝ) :
    HasSum (term x v) (Real.exp (x - v / 2)) := by
  have h := (hasSum_exp x).mul (hasSum_exp (-v / 2)) (summable_norm_term x v).of_norm
  convert h using 1
  · funext p
    rw [term]
  · rw [← Real.exp_add]
    congr 1
    ring

/-- Regrouping by the actual weighted degree gives exactly the explicit finite polynomial. -/
theorem fiber_eq_coefficient (x v : ℝ) (n : ℕ) :
    (∑' p : (fun p : ℕ × ℕ ↦ p.1 + 2 * p.2) ⁻¹' {n}, term x v p) =
      coefficient x v n := by
  have hs : (fun p : ℕ × ℕ ↦ p.1 + 2 * p.2) ⁻¹' {n} = (indices n : Set (ℕ × ℕ)) := by
    ext p
    exact (mem_indices n p).symm
  change (∑' p : {p : ℕ × ℕ | p.1 + 2 * p.2 = n}, term x v p) = _
  change {p : ℕ × ℕ | p.1 + 2 * p.2 = n} = _ at hs
  rw [hs]
  exact Finset.tsum_subtype (indices n) (term x v)

/-- The explicit Wick-polynomial generating series, with every variance including zero. -/
theorem hasSum_coefficient (x v : ℝ) :
    HasSum (coefficient x v) (Real.exp (x - v / 2)) := by
  simpa only [fiber_eq_coefficient] using
    (hasSum_term x v).tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 + 2 * p.2)

/-- Scaling the linear variable and the variance preserves the exact degree `n`. -/
theorem coefficient_smul (r x v : ℝ) (n : ℕ) :
    coefficient (r * x) (r ^ 2 * v) n = r ^ n * coefficient x v n := by
  unfold coefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hn := (mem_indices n p).mp hp
  unfold term
  rw [← hn, pow_add, pow_mul, mul_pow]
  have h : -(r ^ 2 * v) / 2 = r ^ 2 * (-v / 2) := by ring
  rw [h, mul_pow]
  ring

/-- Absolute values of all finite polynomial coefficients have an exponential envelope. -/
theorem norm_coefficient_le (x v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    ‖coefficient x v n‖ ≤ Real.exp (|x| + v / 2) := by
  have he : ∀ p, ‖term x v p‖ = term |x| (-v) p := by
    intro p
    simp only [term, norm_div, norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast,
      abs_neg, abs_of_nonneg hv, abs_of_pos (by norm_num : (0 : ℝ) < 2), neg_neg]
  calc
    _ ≤ ∑ p ∈ indices n, ‖term x v p‖ := norm_sum_le _ _
    _ ≤ ∑' p, ‖term x v p‖ :=
      (summable_norm_term x v).sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
    _ = Real.exp (|x| + v / 2) := by
      simp only [he]
      convert (hasSum_term |x| (-v)).tsum_eq using 1
      congr 1
      ring

/-- A geometric envelope gives absolute Lp convergence after a single Gaussian bound. -/
theorem norm_coefficient_le_geometric (x v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    ‖coefficient x v n‖ ≤ (1 / 2 : ℝ) ^ n * Real.exp (2 * |x| + 2 * v) := by
  have h := norm_coefficient_le (2 * x) (2 ^ 2 * v) (mul_nonneg (sq_nonneg _) hv) n
  rw [coefficient_smul, norm_mul, norm_pow] at h
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  have he : Real.exp (|2 * x| + 2 ^ 2 * v / 2) = Real.exp (2 * |x| + 2 * v) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [he, show ‖(2 : ℝ)‖ = 2 by norm_num] at h
  calc
    _ ≤ Real.exp (2 * |x| + 2 * v) / 2 ^ n := (le_div_iff₀ hp).mpr (by linarith)
    _ = _ := by rw [one_div, inv_pow]; ring

end PAM.WickPolynomial
