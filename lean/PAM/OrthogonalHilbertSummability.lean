module

public import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Unconditional summability of square-summable orthogonal Hilbert vectors

This reusable Hilbert-space foundation has no graph, stochastic process,
covariance bound, point evaluations or evaluation vectors.
-/

@[expose] public section
open scoped Topology
noncomputable section

namespace PAM.OrthogonalHilbertSeries
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Square-summable orthogonal Hilbert vectors are unconditionally summable. -/
theorem summable (X : I → E) (ho : ∀ i j, i ≠ j → inner ℝ (X i) (X j) = 0)
    (he : Summable (fun i ↦ ‖X i‖ ^ 2)) : Summable X := by
  let S (i : I) := Submodule.span ℝ ({X i} : Set E)
  have horth : OrthogonalFamily ℝ (fun i ↦ S i) (fun i ↦ (S i).subtypeₗᵢ) := by
    intro i j hij u v
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp v.property
    change inner ℝ u.val v.val = 0
    rw [← ha, ← hb, real_inner_smul_left, real_inner_smul_right, ho i j hij, mul_zero, mul_zero]
  have hh := horth.summable_iff_norm_sq_summable
    (fun i ↦ (⟨X i, Submodule.mem_span_singleton_self (X i)⟩ : S i))
  exact hh.mpr he

end PAM.OrthogonalHilbertSeries
