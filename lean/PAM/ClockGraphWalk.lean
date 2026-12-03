module

public import PAM.ExponentialClock
public import PAM.GraphPoissonization

/-!
# The common arrival-clock graph path

The clock and the constructed infinite discrete graph trajectory are coupled
by their actual product probability measure. The resulting position is jointly
measurable and has a finite step-path description on every bounded horizon.
Identification of all clock count laws with Poisson laws remains separate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Classical

noncomputable section

namespace PAM.ClockGraphWalk

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- The common clock/trajectory sample space. -/
abbrev Sample (V : Type*) := (ℕ → ℝ) × (ℕ → V)

/-- The actual independent coupling, on one space for all observation times. -/
def law (x : V) : Measure (Sample V) :=
  ExponentialWaiting.law.prod (GraphDiscreteWalk.law G x)

/-- The common graph-path law is a probability measure. -/
instance law_isProbability (x : V) : IsProbabilityMeasure (law G x) := by
  unfold law
  infer_instance

/-- The clock is independent of the entire discrete graph trajectory. -/
theorem clock_indep_trajectory (x : V) : IndepFun Prod.fst Prod.snd (law G x) :=
  indepFun_prod measurable_id measurable_id

/-- The physical graph position at time t, using the same sample for all t. -/
def position (t : ℝ≥0) (z : Sample V) : V := z.2 (ExponentialClock.count t z.1)

omit [Countable V] [MeasurableSingletonClass V] in
/-- The common position field is jointly measurable in time and path sample. -/
theorem measurable_position : Measurable (Function.uncurry (position (V := V))) := by
  change Measurable (GraphPoissonization.position ∘ fun p : ℝ≥0 × Sample V ↦
    (ExponentialClock.count p.1 p.2.1, p.2.2))
  apply (GraphPoissonization.measurable_position (V := V)).comp
  exact (ExponentialClock.measurable_count.comp
    (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The path is constant on every actual half-open arrival interval, including loop rings. -/
theorem position_interval (z : Sample V) (t : ℝ≥0) (n : ℕ)
    (hl : ExponentialClock.arrival z.1 n ≤ t)
    (hu : t < ExponentialClock.arrival z.1 (n + 1)) : position t z = z.2 n := by
  rw [position, (ExponentialClock.count_eq_iff t z.1 n).mpr ⟨hl, hu⟩]

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Every bounded horizon uses only finitely many vertices from this actual trajectory. -/
theorem position_mem_finite (z : Sample V) (T t : ℝ≥0) (ht : t ≤ T) :
    position t z ∈ (Finset.range (ExponentialClock.count T z.1 + 1)).image z.2 := by
  apply Finset.mem_image.mpr
  exact ⟨ExponentialClock.count t z.1,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (ExponentialClock.monotone_count z.1 ht)), rfl⟩

/-- The full common path sample can be coupled independently of any original noise space. -/
theorem path_indep_noise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : V) :
    IndepFun Prod.fst Prod.snd ((law G x).prod μ) :=
  indepFun_prod measurable_id measurable_id

end PAM.ClockGraphWalk
