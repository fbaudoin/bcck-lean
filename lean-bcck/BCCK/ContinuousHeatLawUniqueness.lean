module

public import BCCK.DyadicPathMeasurable

/-! # Probability laws on continuous paths are determined by dyadic trajectories -/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace BCCK.ContinuousHeatLawUniqueness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

open DyadicPathMeasurable
open scoped NNReal

/-- The common full grid marginals identify the continuous path law itself. -/
theorem eq_of_grids (P Q : Measure C(ℝ≥0, X))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : ∀ n, P.map (grid n) = Q.map (grid n)) : P = Q := by
  apply ext_of_generate_finite (gridSets (X := X)) generate_gridSets.symm isPiSystem_gridSets
  · rintro _ ⟨n, A, hA, rfl⟩
    have he := congrArg (fun R : Measure (ℕ → X) ↦ R A) (h n)
    simpa only [Measure.map_apply (measurable_grid n) hA] using he
  · simp

end BCCK.ContinuousHeatLawUniqueness
