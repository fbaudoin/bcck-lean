module

public import PAM.PicardOrthogonality
public import PAM.PicardSharpBounds
public import PAM.PicardSolution
public import PAM.OrthogonalL2Series

/-!
# Exact second-moment series of actual Picard terms

All orthogonality hypotheses are discharged by the actual Itô construction.
This identifies energies of iterated Itô terms, not yet tensor-kernel energies
of normalized multiple Wiener integrals.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace PAM.PicardConstruction

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)

/-- The actual Picard energy series converges to the constructed solution energy. -/
theorem hasSum_term_energy (f : G.Bounded) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2)
      (‖(field G N β L hL hd f).sectionLp t x‖ ^ 2) := by
  apply OrthogonalL2Series.hasSum_norm_sq
  · rw [field_sectionLp]
    exact (term_summable_norm G N β L hL hd f t x).of_norm.hasSum
  · intro n m hnm
    exact inner_term_eq_zero G N β β L hL hd f f n m hnm t t x x

/-- Exact equality of the scalar solution moment and the constructed Picard energy series. -/
theorem field_secondMoment_eq_tsum (f : G.Bounded) (t : ℝ≥0) (x : V) :
    (∫ ω, ((field G N β L hL hd f).value t x ω) ^ 2 ∂μ) =
      ∑' n, ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2 := by
  rw [← MildSolution.Field.norm_sectionLp_sq]
  exact (hasSum_term_energy G N β L hL hd f t x).tsum_eq.symm

/-- The scalar moments of the actual Picard terms sum to the actual solution moment. -/
theorem hasSum_term_secondMoment (f : G.Bounded) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ ∫ ω, ((term G N β L hL hd f n).value t x ω) ^ 2 ∂μ)
      (∫ ω, ((field G N β L hL hd f).value t x ω) ^ 2 ∂μ) := by
  simpa only [← MildSolution.Field.norm_sectionLp_sq] using
    hasSum_term_energy G N β L hL hd f t x

/-- Every actual solution has the constructed Picard series as its L² sections.
The finite diagonal condition is the only covariance-bound premise. -/
theorem solution_hasSum_term (f : G.Bounded) (S : MildSolution.Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ (term G N β L hL hd f n).sectionLp t x) (S.field.sectionLp t x) := by
  have he := S.sectionLp_eq_of_diagonalBound_lt_top (solution G N β L hL hd f) hfin t x
  change S.field.sectionLp t x = (field G N β L hL hd f).sectionLp t x at he
  rw [he, field_sectionLp]
  exact (term_summable_norm G N β L hL hd f t x).of_norm.hasSum

/-- Exact second-moment identity for every actual mild solution and the actual
iterated Itô terms. Neither chaos identification nor orthogonality is assumed. -/
theorem solution_secondMoment_eq_tsum (f : G.Bounded) (S : MildSolution.Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    (∫ ω, (S.value t x ω) ^ 2 ∂μ) =
      ∑' n, ‖(term G N β L hL hd f n).sectionLp t x‖ ^ 2 := by
  change (∫ ω, (S.field.value t x ω) ^ 2 ∂μ) = _
  rw [← MildSolution.Field.norm_sectionLp_sq]
  exact (OrthogonalL2Series.hasSum_norm_sq _ _
    (solution_hasSum_term G N β L hL hd f S hfin t x)
    (fun n m hnm ↦ inner_term_eq_zero G N β β L hL hd f f n m hnm t t x x)).tsum_eq.symm

/-- The original extended covariance supremum supplies all real-bound parameters
in the exact Picard second-moment series. -/
theorem solution_secondMoment_eq_tsum_diagonalBound (f : G.Bounded)
    (S : MildSolution.Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    (∫ ω, (S.value t x ω) ^ 2 ∂μ) =
      ∑' n, ‖(term G N β (Covariance.diagonalBound N.covariance).toReal
        Covariance.toReal_diagonalBound_nonneg
        (Covariance.diag_le_toReal_diagonalBound hfin) f n).sectionLp t x‖ ^ 2 :=
  solution_secondMoment_eq_tsum G N β _ _ _ f S hfin t x

/-- Orthogonality and the sharp Picard estimates give the sharp exponential
moment bound directly from the exact energy series. -/
theorem field_secondMoment_le_exp_of_series (f : G.Bounded) (t : ℝ≥0) (x : V) :
    (∫ ω, ((field G N β L hL hd f).value t x ω) ^ 2 ∂μ) ≤
      ‖f‖ ^ 2 * Real.exp (β ^ 2 * L * t) := by
  rw [field_secondMoment_eq_tsum]
  exact tsum_term_moment_le_exp G N β L hL hd f t x

end PAM.PicardConstruction
