module

public import PAM.ClockPoissonLaw
public import PAM.ClockGraphWalk

/-!
# Physical heat-kernel law of the common graph path

The existing common clock path has the same marginal law as the earlier
one-time Poisson mixture. Thus its actual vertex probabilities retain the
original physical mass, and its bounded expectations are the heat evolution.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace PAM.ClockHeatKernel

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- The common clock count and untouched graph trajectory have the actual product law. -/
theorem count_trajectory_hasLaw (t : ℝ≥0) (x : V) :
    HasLaw (fun z : ClockGraphWalk.Sample V ↦ (ExponentialClock.count t z.1, z.2))
      (GraphPoissonization.law G t x) (ClockGraphWalk.law G x) := by
  have hm := ClockPoissonLaw.measurable_count t
  have hc : HasLaw (fun z : ClockGraphWalk.Sample V ↦ ExponentialClock.count t z.1)
      (poissonMeasure t) (ClockGraphWalk.law G x) :=
    (ClockPoissonLaw.count_hasLaw t).comp (measurePreserving_fst.hasLaw)
  have hw : HasLaw (Prod.snd : ClockGraphWalk.Sample V → (ℕ → V))
      (GraphDiscreteWalk.law G x) (ClockGraphWalk.law G x) := measurePreserving_snd.hasLaw
  exact ((ClockGraphWalk.clock_indep_trajectory G x).comp hm measurable_id).hasLaw_prod hc hw

/-- The actual common position has the previously identified physical heat law. -/
theorem position_hasLaw (t : ℝ≥0) (x : V) :
    HasLaw (ClockGraphWalk.position t) (GraphPoissonization.positionLaw G t x)
      (ClockGraphWalk.law G x) := by
  exact (hasLaw_map GraphPoissonization.measurable_position.aemeasurable).comp
    (count_trajectory_hasLaw G t x)

/-- Every bounded physical observable of the common path evolves by the heat semigroup. -/
theorem integral_position (t : ℝ≥0) (x : V) (f : G.Bounded) :
    (∫ z, f (ClockGraphWalk.position t z) ∂ClockGraphWalk.law G x) =
      G.boundedHeatOperator t f x := by
  have h := (position_hasLaw G t x).integral_comp
    (f := fun y ↦ f y) Measurable.of_discrete.aestronglyMeasurable
  exact h.trans (GraphPoissonization.integral_positionLaw G t x f)

/-- The common path's actual vertex probability is q_t(x,y) times the physical mass m(y). -/
theorem position_singleton (t : ℝ≥0) (x y : V) :
    ClockGraphWalk.law G x {z | ClockGraphWalk.position t z = y} =
      ENNReal.ofReal (G.heatKernel t x y * G.mass y) := by
  have h := (position_hasLaw G t x).measure_eq (measurableSet_singleton y)
  exact h.trans (GraphPoissonization.positionLaw_singleton G t x y)

/-- The physical normalization also holds as an equality of real probabilities. -/
theorem position_real_singleton (t : ℝ≥0) (x y : V) :
    (ClockGraphWalk.law G x).real {z | ClockGraphWalk.position t z = y} =
      G.heatKernel t x y * G.mass y := by
  have h := (position_hasLaw G t x).measureReal_eq (measurableSet_singleton y)
  exact h.trans (GraphPoissonization.positionLaw_real_singleton G t x y)

end PAM.ClockHeatKernel
