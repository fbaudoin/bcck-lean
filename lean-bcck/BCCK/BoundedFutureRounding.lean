module

public import BCCK.FiniteGridStopping

/-! # Actual measurable finite rounding of bounded positive future times

The explicit finite time grid and its proved error bound construct the
approximation. These are random observables of a given past, not stopping times
of a later filtration, and no random-time Markov identity is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BoundedFutureRounding
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The actual finite minimum is measurable whenever its selected events are measurable. -/
theorem measurable_first (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T : ℝ≥0)
    (hE : ∀ s ∈ q, MeasurableSet (E s)) : Measurable (FiniteGridStopping.first q E T) := by
  let ℱ : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hs := FiniteGridStopping.isStoppingTime ℱ q E T hE
  have hm := hs.measurable.untopD (0 : ℝ≥0)
  have hle : hs.measurableSpace ≤ mΩ := hs.measurableSpace_le
  simpa only [WithTop.untopD_coe] using hm.mono hle le_rfl

/-- Literal first selected uniform-grid value, truncated only at the stated deterministic bound. -/
def round (r : Ω → ℝ≥0) (U δ : ℝ≥0) : Ω → ℝ≥0 :=
  FiniteGridStopping.first (FiniteGridStopping.grid U δ) (fun s ↦ {ω | r ω ≤ s}) U

/-- A future variable measurable in the actual past has a rounding measurable in that same past. -/
theorem measurable_round (r : Ω → ℝ≥0) (hr : Measurable r) (U δ : ℝ≥0) :
    Measurable (round r U δ) :=
  measurable_first _ _ U (fun _ _ ↦ measurableSet_le hr measurable_const)

omit mΩ in
/-- The actual rounded value belongs to a finite deterministic support. -/
theorem round_mem (r : Ω → ℝ≥0) (U δ : ℝ≥0) (ω : Ω) :
    round r U δ ω ∈ insert U (FiniteGridStopping.grid U δ) :=
  FiniteGridStopping.first_mem _ _ U ω

omit mΩ in
/-- The exact derived error interval is upward and at most one actual grid step. -/
theorem round_bounds (r : Ω → ℝ≥0) (U δ : ℝ≥0) (hδ : 0 < δ)
    (hrU : ∀ ω, r ω ≤ U) (ω : Ω) : r ω ≤ round r U δ ω ∧ round r U δ ω ≤ r ω + δ := by
  simpa only [round, min_eq_left (hrU ω)] using FiniteGridStopping.round_bounds r U δ hδ ω

omit mΩ in
/-- Positive future times have positive rounded future times; the zero kernel is never used. -/
theorem round_pos (r : Ω → ℝ≥0) (U δ : ℝ≥0) (hδ : 0 < δ)
    (hrU : ∀ ω, r ω ≤ U) (hr : ∀ ω, 0 < r ω) (ω : Ω) : 0 < round r U δ ω :=
  (hr ω).trans_le (round_bounds r U δ hδ hrU ω).1

omit mΩ in
/-- Refinement converges at EVERY original sample, with no probabilistic approximation premise. -/
theorem tendsto_round (r : Ω → ℝ≥0) (U : ℝ≥0) (hrU : ∀ ω, r ω ≤ U)
    (δ : ℕ → ℝ≥0) (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) (ω : Ω) :
    Tendsto (fun n ↦ round r U (δ n) ω) atTop (𝓝 (r ω)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n ↦ r ω + δ n) atTop (𝓝 (r ω)) from ?_)
    (fun n ↦ (round_bounds r U (δ n) (hδ n) hrU ω).1)
    (fun n ↦ (round_bounds r U (δ n) (hδ n) hrU ω).2)
  simpa only [add_zero] using tendsto_const_nhds.add hlim

end BCCK.BoundedFutureRounding
