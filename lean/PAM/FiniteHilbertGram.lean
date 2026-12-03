module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Finite Gram identities and their original Hilbert norms -/

@[expose] public section

noncomputable section

namespace PAM.FiniteHilbertGram

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A proved generator pairing equality gives the full finite linear pairing. -/
theorem inner_linearCombination (v : ι → E) (w : ι → F)
    (hv : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (w i) (w j))
    (c d : ι →₀ ℝ) :
    inner ℝ (Finsupp.linearCombination ℝ v c) (Finsupp.linearCombination ℝ v d) =
      inner ℝ (Finsupp.linearCombination ℝ w c) (Finsupp.linearCombination ℝ w d) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    real_inner_smul_left, real_inner_smul_right, hv]

/-- Equal squared Hilbert energies have equal original nonnegative norms. -/
theorem norm_eq (x : E) (y : F) (h : inner ℝ x x = inner ℝ y y) : ‖x‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using h

end PAM.FiniteHilbertGram
