module
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Injectivity of a genuine Hilbert completion embedding

An ambient representation of every dense core test rules out hidden energy
vectors in the kernel of the completed inclusion. No closed-form or capacity
identification is assumed. -/

@[expose] public section

open scoped InnerProductSpace
open UniformSpace
noncomputable section
namespace BCCK.CompletionEmbedding
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H)
  (test : V → H) (ht : ∀ u v, inner ℝ u v = inner ℝ (j u) (test v))

include ht in
theorem inner_extension (u : Completion V) (v : V) :
    inner ℝ u (v : Completion V) = inner ℝ (j.fromCompletion u) (test v) := by
  refine Completion.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  simpa only [Completion.inner_coe, ContinuousLinearMap.fromCompletion_apply_coe] using ht a v

include ht in
theorem injective_extension : Function.Injective j.fromCompletion := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hz : ∀ v : Completion V, inner ℝ u v = 0 := by
    intro v
    refine Completion.induction_on v (isClosed_eq (by fun_prop) continuous_const) ?_
    intro a
    rw [inner_extension j test ht, hu, inner_zero_left]
  exact inner_self_eq_zero.mp (hz u)
end BCCK.CompletionEmbedding
