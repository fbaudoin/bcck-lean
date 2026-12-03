module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Measure consequences of the BCCK Ahlfors bounds

The paper's positive-dimensional upper ball bound forces singleton-nullness
and finite measure of every finite-radius ball. Countably many balls about one
point cover the whole metric space, giving sigma-finiteness on the original
measure, without a finite-total-measure premise. These are prerequisites for
interpreting singular kernels, not a construction of the kernels themselves.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

namespace BCCK.AhlforsMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Any positive-dimensional Ahlfors upper bound makes every singleton null. -/
theorem measure_singleton_eq_zero (dh C : ℝ) (hdh : 0 < dh)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh))
    (x : X) : μ {x} = 0 := by
  have hc : ContinuousAt (fun r : ℝ ↦ C * r ^ dh) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 dh (Or.inr hdh.le))
  have ht : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ dh)) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc.tendsto
    simpa [Function.comp_def, Real.zero_rpow hdh.ne'] using h.mono_left nhdsWithin_le_nhds
  apply le_antisymm ?_ bot_le
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hball x r hr)

/-- Singleton-nullness is derived from the source upper bound, not assumed. -/
theorem nullSingletonClass (dh C : ℝ) (hdh : 0 < dh)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    NullSingletonClass μ :=
  ⟨measure_singleton_eq_zero dh C hdh hball⟩

/-- The finite real upper bound excludes infinite measure of every positive-radius ball. -/
theorem measure_ball_lt_top (dh C : ℝ)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh))
    (x : X) (r : ℝ) (hr : 0 < r) : μ (ball x r) < ∞ :=
  (hball x r hr).trans_lt ENNReal.ofReal_lt_top

/-- Finite balls at a fixed point give sigma-finiteness, without compactness or finite volume. -/
theorem sigmaFinite_of_finite_balls (o : X)
    (hball : ∀ r : ℝ, 0 < r → μ (ball o r) < ∞) : SigmaFinite μ := by
  let S : μ.FiniteSpanningSetsIn univ :=
    { set := fun n ↦ ball o (n + 1)
      set_mem := fun _ ↦ mem_univ _
      finite := fun n ↦ hball (n + 1) (by positivity)
      spanning := Metric.iUnion_ball_nat_succ o }
  exact S.sigmaFinite

/-- The Ahlfors upper ball bound supplies sigma-finiteness of the original measure. -/
theorem sigmaFinite (o : X) (dh C : ℝ)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    SigmaFinite μ :=
  sigmaFinite_of_finite_balls o (fun r hr ↦ measure_ball_lt_top dh C hball o r hr)

/-- A measurable diagonal has zero product mass once the source upper bound is supplied.
Measurability is explicit: deriving it from the full continuum geometry is a separate task. -/
theorem measure_diagonal_of_measurable (dh C : ℝ) (hdh : 0 < dh)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh))
    (hdiag : MeasurableSet (diagonal X)) : μ.prod μ (diagonal X) = 0 := by
  have : NullSingletonClass μ := nullSingletonClass dh C hdh hball
  apply Measure.measure_prod_null_of_ae_null hdiag
  apply Filter.Eventually.of_forall
  intro x
  change μ {y | x = y} = 0
  simp

/-- Borel second-countable metric spaces provide the measurable diagonal required above.
No second-countability claim is inferred from an upper ball bound alone. -/
theorem measure_diagonal_of_secondCountable [BorelSpace X] [SecondCountableTopology X]
    (dh C : ℝ) (hdh : 0 < dh)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    μ.prod μ (diagonal X) = 0 :=
  measure_diagonal_of_measurable dh C hdh hball measurableSet_diagonal

end BCCK.AhlforsMeasure
