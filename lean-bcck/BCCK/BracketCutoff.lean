module
public import BCCK.GivenBracketConvergence

/-! # Exact pathwise brackets under the original deterministic horizon cutoff -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
namespace BCCK.BracketCutoff
variable {Ω H : Type*} [NormedAddCommGroup H]

/-- The literal original cutoff does not change any pathwise bracket at its horizon. -/
theorem bracket_eq (T : ℝ≥0) (ψ : ℝ≥0 × Ω → H) (ω : Ω) :
    GivenBracketConvergence.bracket T (GivenItoLpContinuity.cutoff T ψ) ω =
      GivenBracketConvergence.bracket T ψ ω := by
  unfold GivenBracketConvergence.bracket
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hm : (s,ω) ∈ Ioc 0 T ×ˢ (univ : Set Ω) := ⟨hs, mem_univ _⟩
  exact congrArg (fun x : H ↦ ‖x‖^2)
    (indicator_of_mem (s := Set.prod (Ioc 0 T) (univ : Set Ω)) hm ψ)

/-- The actual deterministic cutoff has literal value zero off its horizon. -/
theorem zero_off (T : ℝ≥0) (ψ : ℝ≥0 × Ω → H) (q : ℝ≥0 × Ω)
    (h : q ∉ Ioc 0 T ×ˢ (univ : Set Ω)) : GivenItoLpContinuity.cutoff T ψ q = 0 := by
  exact indicator_of_notMem h _

/-- A genuine pointwise bound is preserved by the exact cutoff. -/
theorem norm_le (T R : ℝ≥0) (ψ : ℝ≥0 × Ω → H) (hb : ∀ q, ‖ψ q‖ ≤ R) (q : ℝ≥0 × Ω) :
    ‖GivenItoLpContinuity.cutoff T ψ q‖ ≤ R := by
  classical
  by_cases hq : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · have he : GivenItoLpContinuity.cutoff T ψ q = ψ q :=
      indicator_of_mem (s := Set.prod (Ioc 0 T) (univ : Set Ω)) hq ψ
    exact he ▸ hb q
  · rw [zero_off T ψ q hq,norm_zero]
    exact R.coe_nonneg

end BCCK.BracketCutoff
