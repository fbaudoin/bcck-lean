module
public import BCCK.FormCapacitySeries
/-! # Small genuine capacity covers and zero-capacity exceptional limsups

Tails of an actual norm-summable family of nonnegative open-set form tests
construct genuine open covers with capacity tending to zero. Monotonicity and
the proved tail cost show the actual limsup exceptional set has capacity zero.
No countable capacity subadditivity, quasi-continuity or hitting theorem is
assumed. These are explicit test-series consequences of the original normed
form inclusion, on a possibly infinite spatial measure.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FormCapacityTail
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ)
  (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) (u : ℕ → V)
  (hu : Summable (fun n ↦ ‖u n‖))
  (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ (j (u n) : X → ℝ) x)
  (ht : ∀ n, ∀ᵐ x ∂μ.restrict (U n), 1 ≤ (j (u n) : X → ℝ) x)

include hU hu hn ht in
/-- Each actual tail series is a genuine test on the corresponding open tail union. -/
theorem tail_bound (N : ℕ) :
    FormCapacity.capacity μ j (⋃ n, U (n+N)) ≤
      ENNReal.ofReal ((∑' n, ‖u (n+N)‖)^2) :=
  FormCapacitySeries.countable_cover_capacity_le μ j (fun n ↦ U (n+N))
    (fun n ↦ hU (n+N)) (fun n ↦ u (n+N))
    (hu.comp_injective (add_left_injective N)) (fun n ↦ hn (n+N)) (fun n ↦ ht (n+N))

include hU hu hn ht in
/-- Actual norm tails produce an open tail cover of arbitrarily small squared capacity cost. -/
theorem exists_small_open_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, IsOpen (⋃ n, U (n+N)) ∧
      FormCapacity.capacity μ j (⋃ n, U (n+N)) ≤ ENNReal.ofReal (ε^2) := by
  have hlim := tendsto_sum_nat_add (fun n ↦ ‖u n‖)
  have hsmall : ∀ᶠ N in atTop, (∑' n, ‖u (n+N)‖) < ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨N,hN⟩ := hsmall.exists
  refine ⟨N,isOpen_iUnion (fun n ↦ hU (n+N)),?_⟩
  exact (tail_bound μ j U hU u hu hn ht N).trans (ENNReal.ofReal_le_ofReal
    ((sq_le_sq₀ (tsum_nonneg (fun _ ↦ norm_nonneg _)) hε.le).mpr hN.le))
include hU hu hn ht in
/-- The actual limsup of the tested open exceptional sets has zero variational capacity. -/
theorem capacity_limsup_zero :
    FormCapacity.capacity μ j (⋂ N, ⋃ n, U (n+N)) = 0 := by
  have hlim : Tendsto (fun N ↦ (∑' n, ‖u (n+N)‖)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_sum_nat_add (fun n ↦ ‖u n‖)).pow 2
  have he : Tendsto (fun N ↦ ENNReal.ofReal ((∑' n, ‖u (n+N)‖)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  apply le_antisymm _ zero_le
  apply ge_of_tendsto he
  exact Eventually.of_forall (fun N ↦ (FormCapacity.capacity_mono μ j
    (iInter_subset (fun N ↦ ⋃ n, U (n+N)) N)).trans (tail_bound μ j U hU u hu hn ht N))
end BCCK.FormCapacityTail
