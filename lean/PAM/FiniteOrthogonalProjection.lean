module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Finite projection onto an orthogonal family, allowing zero vectors

Division by a vanishing squared norm gives zero. The resulting residual is
orthogonal to every original vector, so covariance-null directions do not
require a nondegeneracy assumption in later Gaussian factorizations.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace PAM.FiniteOrthogonalProjection

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The original signed projection coefficient, with its null-direction convention. -/
def coefficient (h : H) (k : ι → H) (i : ι) : ℝ := inner ℝ h (k i) / ‖k i‖ ^ 2

/-- The finite projected part in the original Hilbert space. -/
def projection (h : H) (k : ι → H) : H := ∑ i, coefficient h k i • k i

/-- The actual residual after the finite orthogonal projection. -/
def residual (h : H) (k : ι → H) : H := h - projection h k

omit [Fintype ι] in
/-- Multiplying back by the squared norm recovers every original pairing, even at zero norm. -/
theorem coefficient_mul_norm_sq (h : H) (k : ι → H) (i : ι) :
    coefficient h k i * ‖k i‖ ^ 2 = inner ℝ h (k i) := by
  by_cases hi : k i = 0
  · simp [coefficient, hi]
  · exact div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hi))

/-- The projected part has the original inner product against every orthogonal test vector. -/
theorem inner_projection (h : H) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) (i : ι) :
    inner ℝ (projection h k) (k i) = inner ℝ h (k i) := by
  classical
  rw [projection, sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, coefficient_mul_norm_sq]
  · intro j _ hji
    rw [real_inner_smul_left, hk j i hji, mul_zero]
  · simp

/-- The residual is orthogonal to each original vector, without a norm-positivity premise. -/
theorem inner_residual (h : H) (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) (i : ι) :
    inner ℝ (residual h k) (k i) = 0 := by
  rw [residual, inner_sub_left, inner_projection h k hk i, sub_self]

/-- Residual and projected components sum to the actual original vector. -/
theorem residual_add_projection (h : H) (k : ι → H) :
    residual h k + projection h k = h := sub_add_cancel _ _

end PAM.FiniteOrthogonalProjection
