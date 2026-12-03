module
public import BCCK.DyadicCrossingNull
public import Mathlib.Topology.Order.LeftRight

/-! # Vanishing grid-crossing probabilities exclude all càdlàg jumps -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section

namespace BCCK.DyadicCadlagContinuity
open DyadicGridLaw DyadicClockApproximation DyadicJumpDetection

variable {X Ω I : Type*} [TopologicalSpace X] [MeasurableSpace Ω] [Countable I]

/-- The finite crossing event for one ordered pair of neighborhoods. -/
def crossing (B : ℝ≥0 → Ω → X) (U V : Set X) (δ : ℝ≥0) (L n : ℕ) : Set Ω :=
  {ω | ∃ k < L * 2^n, B (δ + clock n k) ω ∈ U ∧ B (δ + clock n (k+1)) ω ∈ V}

omit [MeasurableSpace Ω] [Countable I] in
theorem eventual_of_jump (B : ℝ≥0 → Ω → X) (ω : Ω)
    {t δ : ℝ≥0} (hδt : δ < t) {z : X}
    (hleft : Tendsto (fun s ↦ B s ω) (𝓝[<] t) (𝓝 z))
    (hright : ContinuousWithinAt (fun s ↦ B s ω) (Ici t) t)
    (L : ℕ) (hL : t - δ < L) {U V : Set X} (hU : U ∈ 𝓝 z) (hV : V ∈ 𝓝 (B t ω)) :
    ∀ᶠ n in atTop, ω ∈ crossing B U V δ L n := by
  let s := t - δ
  have hs : 0 < s := tsub_pos_of_lt hδt
  have hts : δ + s = t := add_tsub_cancel_of_le hδt.le
  let k := fun n ↦ leftIndex n s
  obtain ⟨hl, hr⟩ := tendsto_adjacent hs
  have hadd : Tendsto (fun u : ℝ≥0 ↦ δ + u) (𝓝 s) (𝓝 t) := by
    rw [← hts]
    exact continuousAt_const.add continuousAt_id
  have hl' : Tendsto (fun n ↦ δ + clock n (k n)) atTop (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hadd.comp (tendsto_nhdsWithin_iff.mp hl).1, ?_⟩
    exact Eventually.of_forall fun n ↦ by
      change δ + clock n (k n) < t
      rw [← hts]
      exact add_lt_add_right (adjacent n hs).1 δ
  have hr' : Tendsto (fun n ↦ δ + clock n (k n+1)) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hadd.comp (tendsto_nhdsWithin_iff.mp hr).1, ?_⟩
    exact Eventually.of_forall fun n ↦ by
      change t ≤ δ + clock n (k n+1)
      rw [← hts]
      exact add_le_add_right (adjacent n hs).2 δ
  have hk (n : ℕ) : k n < L * 2^n := by
    have hle : k n ≤ index n s := by
      dsimp [k, leftIndex]
      split <;> omega
    apply hle.trans_lt
    unfold index
    rw [Nat.floor_lt (by positivity)]
    push_cast
    gcongr
    exact_mod_cast hL
  filter_upwards [(hleft.comp hl').eventually hU, (hright.tendsto.comp hr').eventually hV]
    with n hUn hVn
  exact ⟨k n, hk n, hUn, hVn⟩

variable (P : Measure Ω) (B : ℝ≥0 → Ω → X) (U V : I → Set X)

/-- A countable family of separating neighborhoods detects every path jump.
The input path regularity is exactly right continuity and existence of left limits. -/
theorem ae_continuous
    (hsep : ∀ x y : X, x ≠ y → ∃ i, U i ∈ 𝓝 x ∧ V i ∈ 𝓝 y)
    (hcad : ∀ᵐ ω ∂P, (∀ t, ContinuousWithinAt (fun s ↦ B s ω) (Ici t) t) ∧
      ∀ t, ∃ z, Tendsto (fun s ↦ B s ω) (𝓝[<] t) (𝓝 z))
    (hcross : ∀ (i : I) (m L : ℕ), Tendsto
      (fun n ↦ P (crossing B (U i) (V i) (mesh m) L n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := by
  have hnull : ∀ᵐ ω ∂P, ∀ i m L, ¬ ∀ᶠ n in atTop,
      ω ∈ crossing B (U i) (V i) (mesh m) L n := by
    simp only [ae_all_iff]
    intro i m L
    exact DyadicCrossingNull.ae_not_eventually_mem P _ (hcross i m L)
  filter_upwards [hcad, hnull] with ω hω hn
  rw [continuous_iff_continuousAt]
  intro t
  apply continuousAt_iff_continuous_left'_right'.mpr
  refine ⟨?_, (hω.1 t).mono Ioi_subset_Ici_self⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with hzero | ht
  · have he : Iio t = ∅ := by rw [← hzero]; exact Iio_bot
    simp [he, ContinuousWithinAt]
  · obtain ⟨z, hz⟩ := hω.2 t
    have he : z = B t ω := by
      by_contra! hne
      obtain ⟨i, hi, hj⟩ := hsep z (B t ω) hne
      obtain ⟨m, hm⟩ := ((tendsto_order.mp tendsto_mesh_real).2 (t:ℝ)
        (NNReal.coe_pos.mpr ht)).exists
      have hmt : mesh m < t := by exact_mod_cast hm
      obtain ⟨L, hL⟩ := exists_nat_gt (t - mesh m)
      exact hn i m L (eventual_of_jump B ω hmt hz (hω.1 t) L hL hi hj)
    change Tendsto (fun s ↦ B s ω) (𝓝[<] t) (𝓝 (B t ω))
    rwa [he] at hz

end BCCK.DyadicCadlagContinuity
