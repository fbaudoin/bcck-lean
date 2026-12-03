module

public import PAM.OrderedWienerSymmetric

/-! # Actual contractive symmetrization of completed Hilbert tensor powers

The exact 1/n! permutation average is a contraction onto the original fixed-
point symmetric subspace. No stochastic normalization or density is assumed.
-/

@[expose] public section
open scoped Topology BigOperators
noncomputable section
namespace BCCK.HilbertSymmetrization
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The genuine factorial-normalized permutation average contracts the original tensor norm. -/
theorem norm_average_le (n : ℕ) (x : HilbertPower H n) : ‖average H n x‖ ≤ ‖x‖ := by
  classical
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), ‖permute H p x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_pos.mpr hn).le
    _ = ‖x‖ := by
      simp only [LinearIsometry.norm_map, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

/-- Actual bounded projection into the complete fixed-point symmetric Hilbert subspace. -/
def projection (n : ℕ) : HilbertPower H n →L[ℝ] SymmetricPower H n :=
  (average H n).codRestrict (symmetricSubmodule H n) (average_mem H)

/-- The projection retains precisely the original permutation average. -/
theorem coe_projection (n : ℕ) (x : HilbertPower H n) :
    (projection H n x : HilbertPower H n) = average H n x := rfl

/-- Every symmetric vector is fixed, so no additional quotient or smaller space occurs. -/
theorem projection_symmetric (n : ℕ) (x : SymmetricPower H n) : projection H n x = x := by
  apply Subtype.ext
  exact average_eq_self H x

/-- Norm control on the literal original symmetric Hilbert subspace. -/
theorem norm_projection_le (n : ℕ) (x : HilbertPower H n) : ‖projection H n x‖ ≤ ‖x‖ :=
  norm_average_le H n x

/-- Applying symmetrization twice changes no original vector. -/
theorem projection_average (n : ℕ) (x : HilbertPower H n) :
    projection H n (average H n x) = projection H n x :=
  projection_symmetric H n (projection H n x)

/-- Literal pure tensors retain the exact original 1/n! symmetrization convention. -/
theorem projection_pure {n : ℕ} (h : Fin n → H) :
    (projection H n (pureHilbert H h) : HilbertPower H n) = sym H h :=
  average_pureHilbert H h

end BCCK.HilbertSymmetrization
