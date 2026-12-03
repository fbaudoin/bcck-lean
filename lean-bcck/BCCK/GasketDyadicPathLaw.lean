module
public import BCCK.GasketTransitionMoments
public import BCCK.DyadicPathLaw
public import BCCK.GasketProperness

/-! # Continuous dyadic path law for the actual gasket transition rows -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketDyadicPathLaw
open GasketDilationSpace GasketDimensions GasketHeatPointwiseUpper GasketTransition
open GasketTransitionMoments DyadicGridLaw DyadicPathLaw

local instance : PolishSpace Space := GasketProperness.carrier_closed.polishSpace
local instance : Nonempty Space := ⟨GasketInfinitePaths.zero⟩

/-- The source upper estimate provides all dyadic step moments needed for continuous paths. -/
theorem adjacent_row_moments
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hUpper : ∀ t > 0, ∀ x y : Space,
      GasketCanonicalHeat.kernel t x y ≤ A*t^(-hausdorff/walk)*Real.exp (-c*travelExponent t x y)) :
    ∃ C : ℝ≥0, ∀ n (y : Space),
      (∫⁻ z, edist y z^(2*walk) ∂transition (mesh n) y) ≤
        (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^(2:ℝ) := by
  obtain ⟨C,hC⟩ := row_moment_of_subgaussian A c hA hc hUpper (2*walk) (by positivity [positive_walk])
  refine ⟨C,fun n y ↦ ?_⟩
  have h := hC (mesh n) (mesh_pos n) y
  rwa [mul_div_cancel_right₀ _ positive_walk.ne'] at h

/-- The original normalized rows admit a continuous-path probability with their original dyadic marginals. -/
theorem exists_dyadic_pathLaw
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hUpper : ∀ t > 0, ∀ x y : Space,
      GasketCanonicalHeat.kernel t x y ≤ A*t^(-hausdorff/walk)*Real.exp (-c*travelExponent t x y))
    (x : Space) :
    ∃ f : (ℕ → ℕ → Space) → C(ℝ≥0,Space), Measurable f ∧
      (∀ᵐ a ∂ensemble transition x, ∀ n k, f a (clock n k) = a n k) ∧
      IsProbabilityMeasure ((ensemble transition x).map f) ∧
      ∀ t : Time, ((ensemble transition x).map f).map (fun g : C(ℝ≥0,Space) ↦ g t.val) =
        transition t.val x := by
  let : ProperSpace Space := GasketProperness.euclidean_proper
  obtain ⟨C,hrow⟩ := adjacent_row_moments A c hA hc hUpper
  exact exists_pathLaw_of_rows transition transition_zero compose x
    (by positivity [positive_walk] : 0 < 2*walk) (by norm_num : (1:ℝ) < 2) C hrow

end BCCK.GasketDyadicPathLaw
