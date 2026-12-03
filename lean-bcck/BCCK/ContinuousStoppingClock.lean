module
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Pointwise continuity at every finite limit of random clocks -/

@[expose] public section
open Filter
open scoped NNReal Topology

namespace BCCK.ContinuousStoppingClock

/-- In a pathwise continuous process, any sequence of possibly infinite random
clocks converging to a finite clock has convergent sampled states there. This is
the quasi-left-continuity conclusion for increasing sequences of stopping times. -/
theorem tendsto_state {X Ω : Type*} [TopologicalSpace X] (B : ℝ≥0 → Ω → X)
    (hc : ∀ a, Continuous (fun t : ℝ≥0 ↦ B t a))
    (τ : ℕ → Ω → WithTop ℝ≥0) (t : Ω → ℝ≥0) (a : Ω)
    (ht : Tendsto (fun n ↦ τ n a) atTop (𝓝 (t a : WithTop ℝ≥0))) :
    Tendsto (fun n ↦ B (τ n a).untopA a) atTop (𝓝 (B (t a) a)) := by
  have h := (WithTop.tendsto_untopA (WithTop.coe_ne_top (a := t a))).comp ht
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at h
  exact (hc a).continuousAt.tendsto.comp h

end BCCK.ContinuousStoppingClock
