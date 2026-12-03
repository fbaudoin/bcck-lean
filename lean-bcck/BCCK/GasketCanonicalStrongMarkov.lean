module
public import BCCK.GasketTransitionLawIntegration
public import BCCK.DyadicPathStrongMarkov

/-! # Strong Markov property for the original canonical continuous gasket path laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalStrongMarkov
open GasketDilationSpace GasketNormalizedMeasure GasketMeasurablePathKernel
open GasketTransition GasketTransitionLawIntegration GasketCanonicalHeat

def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0,Space)) :=
  DyadicPathPast.natural

def state (t : ℝ≥0) (a : C(ℝ≥0,Space)) : Space := a t

theorem measurable_state (t : ℝ≥0) : Measurable (state t) :=
  ContinuousMap.measurable_eval t

theorem state_continuous (a : C(ℝ≥0,Space)) : Continuous (fun t ↦ state t a) :=
  a.continuous

theorem strongMarkov :
    StrongMarkovStateProperty.FiniteStoppingState law filtration state := by
  apply DyadicPathStrongMarkov.finiteStoppingState law transition transition_zero compose
  · exact GasketContinuousDiffusionLaw.full_grid_marginal
  · intro g
    exact continuous_lintegral _ (ENNReal.continuous_coe.comp g.continuous)
      (nndist g 0 : ℝ≥0∞) ENNReal.coe_ne_top (fun y ↦
        ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g y))
  · exact row_marginal

theorem stopping_density (x : Space) :
    StrongMarkovHeatDensity.FiniteStoppingDensity normalized (law x) filtration state
      (fun t ↦ kernel t) :=
  StrongMarkovStateProperty.finiteStoppingDensity_of_state normalized law filtration state
    measurable_state (fun t ↦ kernel t) transition_density strongMarkov x

end BCCK.GasketCanonicalStrongMarkov
