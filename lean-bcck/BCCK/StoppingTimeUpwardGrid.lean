module
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Upward discretization of every everywhere-finite stopping time -/

@[expose] public section
open Filter MeasureTheory Set
open scoped NNReal Topology
noncomputable section

namespace BCCK.StoppingTimeUpwardGrid

/-- The first nonnegative multiple of the given step at or after the time. -/
def round (δ u : ℝ≥0) : ℝ≥0 := (Nat.ceil (u/δ) : ℝ≥0)*δ

theorem le_round (δ u : ℝ≥0) (hδ : 0 < δ) : u ≤ round δ u := by
  unfold round
  exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)

theorem round_le (δ u : ℝ≥0) (hδ : 0 < δ) : round δ u ≤ u+δ := by
  calc
    _ ≤ (u/δ+1)*δ :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ u/δ from zero_le)).le hδ.le
    _ = _ := by rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]

theorem round_le_grid_iff (δ u : ℝ≥0) (hδ : 0 < δ) (k : ℕ) :
    round δ u ≤ (k : ℝ≥0)*δ ↔ u ≤ (k : ℝ≥0)*δ := by
  unfold round
  rw [mul_le_mul_iff_of_pos_right hδ, Nat.cast_le, Nat.ceil_le, div_le_iff₀ hδ]

theorem countable_range {Ω : Type*} (δ : ℝ≥0) (τ : Ω → ℝ≥0) :
    (Set.range (fun ω ↦ (round δ (τ ω) : WithTop ℝ≥0))).Countable := by
  apply (Set.countable_range (fun k : ℕ ↦ (((k : ℝ≥0)*δ : ℝ≥0) : WithTop ℝ≥0))).mono
  rintro _ ⟨ω,rfl⟩
  exact ⟨Nat.ceil (τ ω/δ), rfl⟩

theorem isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (δ : ℝ≥0) (hδ : 0 < δ) :
    IsStoppingTime ℱ (fun ω ↦ (round δ (τ ω) : WithTop ℝ≥0)) := by
  intro t
  have he : {ω | (round δ (τ ω) : WithTop ℝ≥0) ≤ t} =
      ⋃ k : ℕ, if (k : ℝ≥0)*δ ≤ t then {ω | τ ω ≤ (k : ℝ≥0)*δ} else ∅ := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_iUnion, mem_ite_empty_right]
    constructor
    · intro h
      exact ⟨Nat.ceil (τ ω/δ), h, le_round δ (τ ω) hδ⟩
    · rintro ⟨k,hkt,hs⟩
      exact ((round_le_grid_iff δ (τ ω) hδ k).2 hs).trans hkt
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  split_ifs with hk
  · apply ℱ.mono hk
    simpa only [WithTop.coe_le_coe] using hτ ((k : ℝ≥0)*δ)
  · exact @MeasurableSet.empty Ω (ℱ t)

/-- Shrinking positive steps give pointwise convergence of upward rounding. -/
theorem tendsto_round (δ : ℕ → ℝ≥0) (hδ : ∀ n, 0 < δ n)
    (hl : Tendsto δ atTop (𝓝 0)) (u : ℝ≥0) :
    Tendsto (fun n ↦ round (δ n) u) atTop (𝓝 u) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hl :
      Tendsto (fun n ↦ u+δ n) atTop (𝓝 u))
  · exact fun n ↦ le_round _ u (hδ n)
  · exact fun n ↦ round_le _ u (hδ n)

end BCCK.StoppingTimeUpwardGrid
