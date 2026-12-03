module

public import PAM.PicardConstruction
public import PAM.PredictableFieldLimitConvolution
public import PAM.MildSolutionMomentBound

/-!
# Actual mild solutions constructed by the Picard series

The scalar predictable field, all-time L² sections, local moment bounds,
unconditional spatial convergence, and stochastic limit exchange are supplied
by the construction. Only the original finite extended diagonal supremum is
required in the final constructor.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace PAM.PicardConstruction

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)

/-- The full stochastic convolution commutes with the actual constructed Picard series. -/
theorem hasSum_convolution_term (f : G.Bounded) (t : ℝ≥0) (x : V) :
    HasSum (fun n ↦ BoundedStochasticConvolution.convolution G N
      (term G N β L hL hd f n) β t x)
      (BoundedStochasticConvolution.convolution G N (field G N β L hL hd f) β t x) := by
  apply PredictableFieldLimit.hasSum_convolution_fieldSeries G N
    (term G N β L hL hd f) (term_summable_norm G N β L hL hd f)
    (term_normSum_bound G N β L hL hd f) β L hL hd
  intro T
  exact ⟨normMajorant G β L f T, summable_normMajorant G β L hL f T,
    normMajorant_nonneg G β L f T,
    fun n s hs y ↦ term_norm_le G N β L hL hd f T n s hs y⟩

/-- Summing the actual stochastic recursion gives the mild identity in L². -/
theorem field_mild (f : G.Bounded) (t : ℝ≥0) (x : V) :
    HasSum ((field G N β L hL hd f).component G β t x)
      ((field G N β L hL hd f).sectionLp t x - MildSolution.heatTerm G N f t x) := by
  have hc := hasSum_convolution_term G N β L hL hd f t x
  have hshift : HasSum (fun n ↦ (term G N β L hL hd f (n + 1)).sectionLp t x)
      (BoundedStochasticConvolution.convolution G N (field G N β L hL hd f) β t x) := by
    convert hc using 1
    funext n
    exact convolutionField_sectionLp G N β L hL hd _ t x
  have hfull := HasSum.zero_add (f := fun n ↦ (term G N β L hL hd f n).sectionLp t x) hshift
  have heq := ((term_summable_norm G N β L hL hd f t x).of_norm.hasSum).unique hfull
  rw [← field_sectionLp, term, MildSolution.heatField_sectionLp] at heq
  have hsub : (field G N β L hL hd f).sectionLp t x - MildSolution.heatTerm G N f t x =
      BoundedStochasticConvolution.convolution G N (field G N β L hL hd f) β t x := by
    rw [heq]
    abel
  rw [hsub]
  exact BoundedStochasticConvolution.hasSum_component G N _ β t x L hL hd

/-- An actual mild solution built from predictable Picard terms under a finite real
diagonal bound. None of its construction properties is an additional premise. -/
def solution (f : G.Bounded) : MildSolution.Solution G N f β where
  field := field G N β L hL hd f
  mild := field_mild G N β L hL hd f

/-- The manuscript's bounded-diagonal hypothesis constructs an actual mild solution.
The real constant is derived from finiteness of the original extended supremum. -/
def solution_of_diagonalBound_lt_top (f : G.Bounded) (β : ℝ)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) : MildSolution.Solution G N f β :=
  solution G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg
    (Covariance.diag_le_toReal_diagonalBound hfin) f

/-- Existence and uniqueness of deterministic-time L² sections for signed real
initial profiles, represented by their bounded complex embedding. The constructor
also permits any complex input, interpreted through its real heat profile. -/
theorem exists_unique_sections (f : G.Bounded) (β : ℝ)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) :
    ∃ S : MildSolution.Solution G N f β,
      (∀ R : MildSolution.Solution G N f β, ∀ t x,
        R.field.sectionLp t x = S.field.sectionLp t x) ∧
      (∀ t x, (∫ ω, (S.value t x ω) ^ 2 ∂μ) ≤
        ‖f‖ ^ 2 * Real.exp (β ^ 2 * (Covariance.diagonalBound N.covariance).toReal * t)) := by
  refine ⟨solution_of_diagonalBound_lt_top G N f β hfin, ?_, ?_⟩
  · intro R t x
    exact R.sectionLp_eq_of_diagonalBound_lt_top _ hfin t x
  · intro t x
    exact MildSolution.Solution.moment_le_exp _ hfin t x

end PAM.PicardConstruction
