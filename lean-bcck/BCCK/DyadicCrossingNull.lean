module
public import BCCK.DyadicJumpDetection
public import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Null probability of eventual adjacent-grid crossings -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicCrossingNull

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- If the probability of a crossing tends to zero, eventual crossing is null. -/
theorem ae_not_eventually_mem (A : ℕ → Set Ω)
    (h : Tendsto (fun n ↦ P (A n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ω ∈ A n := by
  rw [ae_iff]
  have htail (N : ℕ) : P (⋂ n ≥ N, A n) = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with n hn
    exact measure_mono (iInter₂_subset n hn)
  convert measure_iUnion_null htail using 1
  congr 1
  ext ω
  simp [eventually_atTop]

end BCCK.DyadicCrossingNull
