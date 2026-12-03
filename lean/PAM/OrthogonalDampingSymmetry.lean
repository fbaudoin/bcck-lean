module

public import PAM.OrthogonalDamping

/-! # Symmetry of real orthogonal multipliers

No density in the ambient space or Gaussian completeness is required.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace PAM.OrthogonalDamping

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℝ (H n)]

/-- A real scalar direct-sum multiplier is symmetric in the actual Hilbert pairing. -/
theorem inner_diagonal (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (x y : lp H 2) :
    inner ℝ (diagonal a ha x) y = inner ℝ x (diagonal a ha y) := by
  simp only [lp.inner_eq_tsum, diagonal_apply, real_inner_smul_left, real_inner_smul_right]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [∀ n, CompleteSpace (H n)]
variable {J : ∀ n, H n →ₗᵢ[ℝ] E} (hJ : OrthogonalFamily ℝ H J)

/-- Orthogonal synthesis and its adjoint transport real multiplier symmetry. -/
theorem inner_multiplier (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (x y : E) :
    inner ℝ (multiplier hJ a ha x) y = inner ℝ x (multiplier hJ a ha y) := by
  let S := hJ.linearIsometry.toContinuousLinearMap
  change inner ℝ (S (diagonal a ha (S.adjoint x))) y =
    inner ℝ x (S (diagonal a ha (S.adjoint y)))
  rw [← S.adjoint_inner_right, inner_diagonal, S.adjoint_inner_left]

/-- The constructed exponential damping is symmetric on the whole ambient Hilbert space. -/
theorem inner_damping (r : ℝ≥0) (x y : E) :
    inner ℝ (damping hJ r x) y = inner ℝ x (damping hJ r y) :=
  inner_multiplier hJ _ _ x y

end PAM.OrthogonalDamping
