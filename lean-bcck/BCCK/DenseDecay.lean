module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.Linarith

/-! # Strong decay from a dense test class

The density step after BCCK `def:fractional-laplacian` concerns a contraction
family on L². No bounded generator or operator exponential is needed here.
Constructing the source L¹∩L² dense class and its heat decay is separate.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace BCCK.DenseDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A contraction family that decays on a dense test class decays on every original vector. -/
theorem tendsto_zero (T : ℝ → E →L[ℝ] E)
    (hcontract : ∀ t ≥ 0, ∀ u : E, ‖T t u‖ ≤ ‖u‖)
    (D : Set E) (hD : Dense D)
    (hdecay : ∀ v ∈ D, Tendsto (fun t : ℝ ↦ T t v) atTop (𝓝 0)) (u : E) :
    Tendsto (fun t : ℝ ↦ T t u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.mp (hD u) (ε / 2) (half_pos hε)
  have ht := Metric.tendsto_nhds.mp (hdecay v hv) (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (0 : ℝ), ht] with t ht₀ ht
  have hsplit : T t u = T t (u - v) + T t v := by rw [map_sub]; abel
  rw [dist_zero_right, hsplit]
  have hnorm : ‖u - v‖ < ε / 2 := by simpa only [dist_eq_norm] using huv
  have hsmall : ‖T t v‖ < ε / 2 := by simpa only [dist_zero_right] using ht
  exact (norm_add_le _ _).trans_lt (by linarith [hcontract t ht₀ (u - v)])

end BCCK.DenseDecay
