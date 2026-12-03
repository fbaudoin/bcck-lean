module
public import BCCK.RealSeriesUniqueness
public import PAM.WickPolynomial

/-! # Exact convolution of actual finite Wick polynomials under compensated addition -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace BCCK.WickCoefficientAddition
open PAM.WickPolynomial

/-- Absolute summability of the literal coefficients follows from the original double series. -/
theorem summable_norm_coefficient (x v : ℝ) : Summable (fun n ↦ ‖coefficient x v n‖) := by
  let d := fun p : ℕ × ℕ ↦ p.1 + 2 * p.2
  have h := summable_norm_term x v
  have hs := h.hasSum.tsum_fiberwise d
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs.summable
  rw [← fiber_eq_coefficient x v n]
  exact norm_tsum_le_tsum_norm (h.comp_injective Subtype.val_injective)

/-- The actual normalized degree n Wick polynomial of a sum has the exact Cauchy coefficients. -/
theorem coefficient_add (x y v w : ℝ) (n : ℕ) :
    coefficient (x+y) (v+w) n = ∑ ij ∈ Finset.antidiagonal n,
      coefficient x v ij.1 * coefficient y w ij.2 := by
  let f := fun r : ℝ ↦ Real.exp (r*(x+y) - r^2*(v+w)/2)
  let a := coefficient (x+y) (v+w)
  let b := fun n ↦ ∑ ij ∈ Finset.antidiagonal n, coefficient x v ij.1 * coefficient y w ij.2
  have hA (r : ℝ) : HasSum (fun n ↦ r^n • a n) (f r) := by
    convert hasSum_coefficient (r*(x+y)) (r^2*(v+w)) using 1
    funext n
    exact (coefficient_smul r (x+y) (v+w) n).symm
  have hB (r : ℝ) : HasSum (fun n ↦ r^n • b n) (f r) := by
    let u := coefficient (r*x) (r^2*v)
    let z := coefficient (r*y) (r^2*w)
    have hu := hasSum_coefficient (r*x) (r^2*v)
    have hz := hasSum_coefficient (r*y) (r^2*w)
    have hp : Summable (fun ij : ℕ × ℕ ↦ u ij.1 * z ij.2) :=
      ((summable_norm_coefficient (r*x) (r^2*v)).mul_norm
        (summable_norm_coefficient (r*y) (r^2*w))).of_norm
    have hs := (summable_sum_mul_antidiagonal_of_summable_mul hp).hasSum
    have ht := hu.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hz.summable hp
    rw [← ht,hu.tsum_eq,hz.tsum_eq,← Real.exp_add] at hs
    have hExp : r*x-r^2*v/2 + (r*y-r^2*w/2) = r*(x+y)-r^2*(v+w)/2 := by ring
    rw [hExp] at hs
    convert hs using 1
    funext k
    dsimp only [b,u,z]
    rw [smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [coefficient_smul,coefficient_smul,← Finset.mem_antidiagonal.mp hij,pow_add]
    ring
  exact congrFun (RealSeriesUniqueness.coefficients_eq f a b
    (Eventually.of_forall hA) (Eventually.of_forall hB)) n

end BCCK.WickCoefficientAddition
