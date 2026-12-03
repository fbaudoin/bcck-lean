module
public import BCCK.GasketCanonicalUpper
public import BCCK.GasketDyadicPathLaw
public import BCCK.GasketTransitionContinuity
public import BCCK.DyadicPathMarginals

/-! # Continuous sample paths with the original all-time gasket transition marginals -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketContinuousDiffusionLaw
open GasketDilationSpace GasketDimensions GasketTransition
open DyadicGridLaw DyadicPathLaw

local instance : PolishSpace Space := GasketProperness.carrier_closed.polishSpace

/-- The actual canonical transition family has continuous all-start path realizations, with
each entire dyadic trajectory having the law of its corresponding original Markov grid. -/
theorem exists_path (x : Space) :
    ∃ P : ProbabilityMeasure C(ℝ≥0,Space),
      (∀ t : ℝ≥0, (P.map (fun a : C(ℝ≥0,Space) ↦ a t) : Measure Space) = transition t x) ∧
      ∀ n, ((P : Measure C(ℝ≥0,Space)).map (fun a : C(ℝ≥0,Space) ↦ fun k ↦ a (clock n k))) =
        gridLaw transition x n := by
  let : ProperSpace Space := GasketProperness.euclidean_proper
  let : Nonempty Space := ⟨x⟩
  obtain ⟨A,c,hA,hc,H⟩ := GasketCanonicalUpper.subgaussian_upper
  have hUpper : ∀ t > 0, ∀ x y : Space,
      GasketCanonicalHeat.kernel t x y ≤ A*t^(-hausdorff/walk)*
        Real.exp (-c*GasketHeatPointwiseUpper.travelExponent t x y) := by
    simpa only [neg_div,GasketHeatPointwiseUpper.travelExponent] using H
  obtain ⟨C,hrow⟩ := GasketDyadicPathLaw.adjacent_row_moments A c hA hc hUpper
  exact DyadicPathMarginals.exists_full_pathLaw_of_rows transition transition_zero compose x
    (by positivity [positive_walk] : 0 < 2*walk) (by norm_num : (1:ℝ) < 2) C hrow
    (GasketTransitionContinuity.continuousOn_at_start x)

/-- A continuous coordinate path law for the original gasket and each fixed start. -/
def pathLaw (x : Space) : ProbabilityMeasure C(ℝ≥0,Space) := (exists_path x).choose

theorem evaluation_marginal (x : Space) (t : ℝ≥0) :
    ((pathLaw x).map (fun a : C(ℝ≥0,Space) ↦ a t) : Measure Space) = transition t x :=
  (exists_path x).choose_spec.1 t

theorem full_grid_marginal (x : Space) (n : ℕ) :
    ((pathLaw x : Measure C(ℝ≥0,Space)).map (fun a : C(ℝ≥0,Space) ↦ fun k ↦ a (clock n k))) =
        gridLaw transition x n :=
  (exists_path x).choose_spec.2 n

end BCCK.GasketContinuousDiffusionLaw
