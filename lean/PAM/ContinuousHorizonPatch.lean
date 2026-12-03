module

public import PAM.JointlyMeasurableVersion

/-!
# Patching continuous processes on increasing deterministic horizons

Countably many continuous processes that agree almost everywhere at each fixed
time of overlap have an actual jointly measurable continuous patch. One
measurable full-measure event controls every horizon and every time of overlap.
The patch is defined by an actual eventually constant limit and repaired by an
entire zero path outside that event.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology Classical

noncomputable section

namespace PAM.ContinuousHorizonPatch

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A countably described event of compatibility on all integer horizon overlaps. -/
def good (X : ℕ → ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | ∀ n m k : ℕ,
    X n (min (TopologicalSpace.denseSeq ℝ≥0 k) (min (n : ℝ≥0) m)) ω =
      X m (min (TopologicalSpace.denseSeq ℝ≥0 k) (min (n : ℝ≥0) m)) ω}

/-- The common compatibility event is measurable using only countably many sections. -/
theorem measurableSet_good (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n, Measurable (Function.uncurry (X n))) : MeasurableSet (good X) := by
  simp only [good, ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro k
  exact measurableSet_eq_fun ((hX n).comp measurable_prodMk_left)
    ((hX m).comp measurable_prodMk_left)

/-- Fixed-time a.e. compatibility gives one full-measure countable compatibility event. -/
theorem ae_good (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hcompat : ∀ (n m : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → t ≤ (m : ℝ≥0) →
      X n t =ᵐ[μ] X m t) :
    ∀ᵐ ω ∂μ, ω ∈ good X := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  apply ae_all_iff.mpr
  intro k
  exact hcompat n m _ ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))

omit [MeasurableSpace Ω] in
/-- On the single good event, continuity extends the dense tests to every overlap time. -/
theorem eq_on_good (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n ω, Continuous (fun t ↦ X n t ω)) (n m : ℕ) (t : ℝ≥0)
    (htn : t ≤ (n : ℝ≥0)) (htm : t ≤ (m : ℝ≥0)) (ω : Ω) (hω : ω ∈ good X) :
    X n t ω = X m t ω := by
  have heq : ∀ s : ℝ≥0, X n (min s (min (n : ℝ≥0) m)) ω =
      X m (min s (min (n : ℝ≥0) m)) ω := by
    intro s
    exact (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on s
      (isClosed_eq ((hX n ω).comp (continuous_id.min continuous_const))
        ((hX m ω).comp (continuous_id.min continuous_const))) (hω n m)
  simpa only [min_eq_left (le_min htn htm)] using heq t

/-- The actual horizon patch, with one entire zero path on exceptional samples. -/
def process (X : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ if ω ∈ good X then limUnder atTop (fun n ↦ X n t ω) else 0

/-- The actual patch is jointly measurable whenever the original processes are. -/
theorem measurable_process (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n, Measurable (Function.uncurry (X n))) :
    Measurable (Function.uncurry (process X)) := by
  have hl : StronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ limUnder atTop (fun n ↦ X n p.1 p.2)) :=
    StronglyMeasurable.limUnder (fun n ↦ (hX n).stronglyMeasurable)
  have hm : MeasurableSet {p : ℝ≥0 × Ω | p.2 ∈ good X} :=
    (measurableSet_good X hX).preimage measurable_snd
  change Measurable ({p : ℝ≥0 × Ω | p.2 ∈ good X}.indicator
    (fun p ↦ limUnder atTop (fun n ↦ X n p.1 p.2)))
  exact hl.measurable.indicator hm

omit [MeasurableSpace Ω] in
/-- On the good event, the defining sequence stabilizes to every valid horizon section. -/
theorem process_eq_on_good (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n ω, Continuous (fun t ↦ X n t ω)) (n : ℕ) (t : ℝ≥0)
    (ht : t ≤ (n : ℝ≥0)) (ω : Ω) (hω : ω ∈ good X) :
    process X t ω = X n t ω := by
  have he : (fun m ↦ X m t ω) =ᶠ[atTop] fun _ ↦ X n t ω := by
    filter_upwards [eventually_ge_atTop n] with m hnm
    exact eq_on_good X hX m n t (ht.trans (by exact_mod_cast hnm)) ht ω hω
  have hl : Tendsto (fun m ↦ X m t ω) atTop (𝓝 (X n t ω)) :=
    (tendsto_congr' he).mpr tendsto_const_nhds
  simpa only [process, ite_eq_left hω] using hl.limUnder_eq

omit [MeasurableSpace Ω] in
/-- Local agreement with a larger integer horizon proves continuity for every sample. -/
theorem continuous_path (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n ω, Continuous (fun t ↦ X n t ω)) (ω : Ω) :
    Continuous (fun t ↦ process X t ω) := by
  by_cases hω : ω ∈ good X
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    apply (hX n ω).continuousAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hn] with u hu
    exact process_eq_on_good X hX n u hu.le ω hω
  · have he : (fun t ↦ process X t ω) = fun _ ↦ (0 : ℝ) := by
      funext t
      simp only [process, ite_eq_right hω]
    rw [he]
    exact continuous_const

/-- At every fixed time, the patch represents every local process whose horizon contains it. -/
theorem process_ae_eq (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n ω, Continuous (fun t ↦ X n t ω))
    (hcompat : ∀ (n m : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → t ≤ (m : ℝ≥0) →
      X n t =ᵐ[μ] X m t)
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0)) : process X t =ᵐ[μ] X n t := by
  filter_upwards [ae_good X hcompat] with ω hω
  exact process_eq_on_good X hX n t ht ω hω

/-- One common full-measure event identifies the patch on every entire integer horizon. -/
theorem ae_all_eq_on_horizon (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n ω, Continuous (fun t ↦ X n t ω))
    (hcompat : ∀ (n m : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → t ≤ (m : ℝ≥0) →
      X n t =ᵐ[μ] X m t) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) → process X t ω = X n t ω := by
  filter_upwards [ae_good X hcompat] with ω hω
  intro n t ht
  exact process_eq_on_good X hX n t ht ω hω

/-- Any continuous process agreeing a.e. with the local sections is indistinguishable
from the actual patch; arbitrary noncontinuous representatives are not included. -/
theorem indistinguishable_of_continuous (X : ℕ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ n ω, Continuous (fun t ↦ X n t ω))
    (hcompat : ∀ (n m : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → t ≤ (m : ℝ≥0) →
      X n t =ᵐ[μ] X m t)
    (Y : ℝ≥0 → Ω → ℝ) (hY : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hmod : ∀ (n : ℕ) (t : ℝ≥0), t ≤ (n : ℝ≥0) → Y t =ᵐ[μ] X n t) :
    ∀ᵐ ω ∂μ, ∀ t, process X t ω = Y t ω := by
  apply JointlyMeasurableVersion.ae_all_eq_of_continuous _ _ (continuous_path X hX) hY
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact (process_ae_eq X hX hcompat n t hn.le).trans (hmod n t hn.le).symm

end PAM.ContinuousHorizonPatch
