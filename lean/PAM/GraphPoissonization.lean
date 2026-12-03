module

public import PAM.GraphDiscreteWalk
public import PAM.BoundedHeatExponential
public import PAM.PoissonOperator
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Independent Poisson sampling of the actual discrete graph walk

For each deterministic t, an independent Poisson(t) variable samples the
constructed infinite discrete trajectory. Its expectations are exactly the
original physical heat evolution. This is a one-time construction: a common
rate-one clock process with independent increments is still a separate task.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM.GraphPoissonization

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- The product law makes the Poisson count independent of the full discrete walk. -/
def law (t : ℝ≥0) (x : V) : Measure (ℕ × (ℕ → V)) :=
  (poissonMeasure t).prod (GraphDiscreteWalk.law G x)

/-- The independent sampling space is a probability space. -/
instance law_isProbability (t : ℝ≥0) (x : V) : IsProbabilityMeasure (law G t x) := by
  unfold law
  infer_instance

/-- The actual sampled position X_N, with no transition-law hypothesis. -/
def position (z : ℕ × (ℕ → V)) : V := z.2 z.1

omit [Countable V] [MeasurableSingletonClass V] in
/-- Random evaluation at the Poisson count is measurable. -/
theorem measurable_position : Measurable (position (V := V)) :=
  measurable_from_prod_countable_right (fun n ↦ measurable_pi_apply n)

/-- The count has its actual Poisson(t) law. -/
theorem count_hasLaw (t : ℝ≥0) (x : V) :
    HasLaw Prod.fst (poissonMeasure t) (law G t x) :=
  measurePreserving_fst.hasLaw

/-- The trajectory retains its constructed infinite-walk law. -/
theorem trajectory_hasLaw (t : ℝ≥0) (x : V) :
    HasLaw Prod.snd (GraphDiscreteWalk.law G x) (law G t x) :=
  measurePreserving_snd.hasLaw

/-- Independence is proved for the count and the entire infinite discrete trajectory. -/
theorem count_indep_trajectory (t : ℝ≥0) (x : V) :
    IndepFun Prod.fst Prod.snd (law G t x) :=
  indepFun_prod measurable_id measurable_id

/-- Every bounded physical observable at the sampled position is integrable. -/
theorem integrable_position (t : ℝ≥0) (x : V) (f : G.Bounded) :
    Integrable (fun z ↦ f (position z)) (law G t x) :=
  GraphTransitionLaw.integrable_observable G _ measurable_position f

/-- Fubini and the proved discrete-walk law give the actual Poisson mixture. -/
theorem integral_position_eq_poisson (t : ℝ≥0) (x : V) (f : G.Bounded) :
    (∫ z, f (position z) ∂law G t x) =
      ∫ n, (G.boundedTransitionOperator ^ n) f x ∂poissonMeasure t := by
  rw [law, integral_prod _ (integrable_position G t x f)]
  simp_rw [position, GraphDiscreteWalk.integral_coordinate]

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The original bounded heat evolution has its exact Poisson-series sum. -/
theorem hasSum_heat (t : ℝ≥0) (x : V) (f : G.Bounded) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(t : ℝ)) * (t : ℝ) ^ n / n.factorial) •
      ((G.boundedTransitionOperator ^ n) f x)) (G.boundedHeatOperator t f x) := by
  have hs := (lp.evalCLM ℂ (fun _ : V ↦ ℂ) ∞ x).hasSum
    (PoissonOperator.hasSum G.boundedTransitionOperator (t : ℝ) f)
  rw [G.boundedHeatOperator_eq_exponential, G.boundedExponential_eq_exp_transition]
  exact hs

/-- Exact bounded-observable identification with the authoritative physical heat kernel. -/
theorem integral_position (t : ℝ≥0) (x : V) (f : G.Bounded) :
    (∫ z, f (position z) ∂law G t x) = G.boundedHeatOperator t f x := by
  rw [integral_position_eq_poisson, integral_poissonMeasure]
  exact (hasSum_heat G t x f).tsum_eq

/-- The actual spatial distribution of the independently sampled trajectory. -/
def positionLaw (t : ℝ≥0) (x : V) : Measure V := (law G t x).map position

/-- The spatial distribution is a probability measure, including time zero. -/
instance positionLaw_isProbability (t : ℝ≥0) (x : V) :
    IsProbabilityMeasure (positionLaw G t x) := by
  unfold positionLaw
  exact (Measure.isProbabilityMeasure_map_iff measurable_position.aemeasurable).mpr inferInstance

/-- All bounded expectations under the actual spatial law equal the physical heat evolution. -/
theorem integral_positionLaw (t : ℝ≥0) (x : V) (f : G.Bounded) :
    (∫ y, f y ∂positionLaw G t x) = G.boundedHeatOperator t f x := by
  rw [positionLaw, integral_map measurable_position.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  exact integral_position G t x f

/-- The actual probability of each vertex is q_t(x,y) times its original physical mass. -/
theorem positionLaw_real_singleton (t : ℝ≥0) (x y : V) :
    (positionLaw G t x).real {y} = G.heatKernel t x y * G.mass y := by
  classical
  have h := integral_positionLaw G t x (lp.single ∞ y (1 : ℂ))
  have hd : (fun z ↦ (lp.single ∞ y (1 : ℂ) : G.Bounded) z) =
      Set.indicator {y} (fun _ ↦ (1 : ℂ)) := by
    ext z
    simp [lp.single_apply, Pi.single_apply, Set.indicator_apply, eq_comm]
  rw [hd, integral_indicator_const _ (measurableSet_singleton y)] at h
  rw [G.boundedHeatOperator_apply, tsum_eq_single y] at h
  · have hr := congrArg Complex.re h
    simpa using hr
  · intro z hz
    simp [lp.single_apply, hz]

/-- The extended probability formula retains the exact original vertex mass. -/
theorem positionLaw_singleton (t : ℝ≥0) (x y : V) :
    positionLaw G t x {y} = ENNReal.ofReal (G.heatKernel t x y * G.mass y) := by
  rw [← positionLaw_real_singleton G t x y, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end PAM.GraphPoissonization
