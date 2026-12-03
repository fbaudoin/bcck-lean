module

public import PAM.IsonormalWickOrthogonal
public import PAM.FiniteOrthogonalProjection
public import Mathlib.Data.Fintype.BigOperators

/-!
# Pairing an actual Wick exponential with an orthogonal Gaussian word

Finite projection plus an independent residual handles arbitrary deterministic
test vectors and covariance-null coordinates. No exponential tilt or Gaussian
moment identity is supplied as a hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

noncomputable section

namespace PAM.IsonormalWickPairing

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
variable (hLaw : ∀ h : H, HasLaw (W h : Ω → ℝ) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) μ)
variable (hJoint : IsGaussianProcess (fun h : H ↦ (W h : Ω → ℝ)) μ)
include hLaw hJoint

/-- The exact signed pairing with every finite orthogonal Gaussian word. -/
theorem integral_word {n : ℕ} (h : H) (k : Fin n → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    (∫ ω, GaussianWickExponential.hilbert W h ω * ∏ i, W (k i) ω ∂μ) =
      ∏ i, inner ℝ h (k i) := by
  let q : Fin (n + 1) → H := Fin.cons (FiniteOrthogonalProjection.residual h k) k
  let a : Fin (n + 1) → ℝ := Fin.cons 1 (FiniteOrthogonalProjection.coefficient h k)
  let b : Fin (n + 1) → Bool := Fin.cons false (fun _ ↦ true)
  have hq : ∀ i j, i ≠ j → inner ℝ (q i) (q j) = 0 := by
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro hij
        exact False.elim (hij rfl)
      · intro _
        exact FiniteOrthogonalProjection.inner_residual h k hk j
    · intro j
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · intro _
        rw [real_inner_comm]
        exact FiniteOrthogonalProjection.inner_residual h k hk i
      · intro hij
        exact hk i j (fun h ↦ hij (congrArg Fin.succ h))
  have hsum : (∑ i, a i • q i) = h := by
    simp only [Fin.sum_univ_succ, a, q, Fin.cons_zero, Fin.cons_succ, one_smul]
    change FiniteOrthogonalProjection.residual h k +
      FiniteOrthogonalProjection.projection h k = h
    exact FiniteOrthogonalProjection.residual_add_projection h k
  have ht := IsonormalWickOrthogonal.integral_test W hLaw hJoint q a b hq
  rw [hsum] at ht
  simpa only [Fin.prod_univ_succ, q, a, b, Fin.cons_zero, Fin.cons_succ,
    Bool.false_eq_true, ↓reduceIte, one_mul,
    FiniteOrthogonalProjection.coefficient_mul_norm_sq] using ht

end PAM.IsonormalWickPairing
