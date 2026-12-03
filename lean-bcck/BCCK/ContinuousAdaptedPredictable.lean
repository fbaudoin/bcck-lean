module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Actual continuous adapted normed-space processes are predictable

Strictly past dense-time samples form predictable approximations. Their
pointwise limit is the original continuous process, including its initial
slice. No filtration right continuity or exceptional-time identification is used.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal Topology

noncomputable section

namespace BCCK.ContinuousAdaptedPredictable

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))

private theorem predictable_indicator (S : Set ℝ≥0) (r : ℝ≥0) (H : Ω → E)
    (hH : StronglyMeasurable[𝓕 r] H)
    (hS : ∀ A, MeasurableSet[𝓕 r] A → MeasurableSet[𝓕.predictable] (S ×ˢ A)) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ S.indicator (fun _ ↦ H ω) t) := by
  apply stronglyMeasurable_iff_measurable_separable.mpr
  constructor
  · intro A hA
    have hrect := hS (H ⁻¹' A) (hH.measurable hA)
    have hslab := hS univ MeasurableSet.univ
    by_cases ha : (0 : E) ∈ A
    · convert hrect.union hslab.compl using 1
      ext p
      by_cases hp : p.1 ∈ S <;> simp [Function.uncurry, hp, ha]
    · convert hrect using 1
      ext p
      by_cases hp : p.1 ∈ S <;> simp [Function.uncurry, hp, ha]
  · apply (hH.isSeparable_range.union ((Set.countable_singleton (0 : E)).isSeparable)).mono
    rintro y ⟨p, rfl⟩
    by_cases hp : p.1 ∈ S
    · exact Or.inl ⟨p.2, by simp only [Function.uncurry, indicator_of_mem hp]⟩
    · exact Or.inr (by simp only [Function.uncurry, indicator_of_notMem hp, mem_singleton_iff])

private theorem exists_past_time (n : ℕ) (t : ℝ≥0) :
    ∃ k, t = 0 ∨ (TopologicalSpace.denseSeq ℝ≥0 k < t ∧
      dist (TopologicalSpace.denseSeq ℝ≥0 k) t < (1 / 2 : ℝ) ^ n) := by
  by_cases ht : t = 0
  · exact ⟨0, Or.inl ht⟩
  have ht0 : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
  let U := {s : ℝ≥0 | dist s t < (1 / 2 : ℝ) ^ n}
  have hU : IsOpen U := (continuous_id.dist continuous_const).isOpen_preimage _ isOpen_Iio
  have htU : t ∈ U := by simp [U]
  have hcl : t ∈ closure (Iio t) := by
    rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, ht0⟩)]
    exact le_refl t
  obtain ⟨k, hs⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    (hU.inter isOpen_Iio) (mem_closure_iff_nhds.mp hcl U (hU.mem_nhds htU))
  exact ⟨k, Or.inr ⟨hs.2, hs.1⟩⟩

private def index (n : ℕ) (t : ℝ≥0) : ℕ := Nat.find (exists_past_time n t)

private def sample (u : ℝ≥0 → Ω → E) (k : ℕ) (t : ℝ≥0) (ω : Ω) : E :=
  ({0} : Set ℝ≥0).indicator (fun _ ↦ u 0 ω) t +
    (Ioi (TopologicalSpace.denseSeq ℝ≥0 k)).indicator
      (fun _ ↦ u (TopologicalSpace.denseSeq ℝ≥0 k) ω) t

private theorem predictable_sample (u : ℝ≥0 → Ω → E) (hu : StronglyAdapted 𝓕 u) (k : ℕ) :
    IsStronglyPredictable 𝓕 (sample u k) := by
  apply StronglyMeasurable.add
  · exact predictable_indicator 𝓕 {0} 0 _ (hu 0)
      (fun _ h ↦ measurableSet_predictable_singleton_bot_prod h)
  · exact predictable_indicator 𝓕 _ _ _ (hu _)
      (fun _ h ↦ measurableSet_predictable_Ioi_prod h)

private def approx (u : ℝ≥0 → Ω → E) (n : ℕ) (t : ℝ≥0) (ω : Ω) : E :=
  sample u (index n t) t ω

private theorem predictable_approx (u : ℝ≥0 → Ω → E) (hu : StronglyAdapted 𝓕 u) (n : ℕ) :
    IsStronglyPredictable 𝓕 (approx u n) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  apply stronglyMeasurable_iff_measurable_separable.mpr
  constructor
  · apply Measurable.find (fun k ↦ (predictable_sample 𝓕 u hu k).measurable)
      (fun k ↦ ?_) (fun p ↦ exists_past_time n p.1)
    have hm : Measurable[𝓕.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
      apply measurable_of_Ioi
      intro t
      simpa only [← prod_univ] using measurableSet_predictable_Ioi_prod (𝓕 := 𝓕)
        (MeasurableSet.univ : MeasurableSet[𝓕 t] (univ : Set Ω))
    change MeasurableSet ((fun p : ℝ≥0 × Ω ↦ p.1) ⁻¹'
      ({0} ∪ (Ioi (TopologicalSpace.denseSeq ℝ≥0 k) ∩
        {t | dist (TopologicalSpace.denseSeq ℝ≥0 k) t < (1 / 2 : ℝ) ^ n})))
    exact ((measurableSet_singleton 0).union
      (isOpen_Ioi.inter ((continuous_const.dist continuous_id).isOpen_preimage _
        isOpen_Iio)).measurableSet).preimage hm
  · apply (IsSeparable.iUnion (fun k ↦ (predictable_sample 𝓕 u hu k).isSeparable_range)).mono
    rintro y ⟨p, rfl⟩
    exact mem_iUnion.mpr ⟨index n p.1, ⟨p, rfl⟩⟩

omit [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E] in
private theorem tendsto_approx (u : ℝ≥0 → Ω → E)
    (hu : ∀ ω, Continuous (fun t ↦ u t ω)) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n ↦ approx u n t ω) atTop (𝓝 (u t ω)) := by
  by_cases ht : t = 0
  · subst t
    simpa only [approx, sample, mem_singleton_iff, indicator_of_mem, not_lt_zero,
      mem_Ioi, not_false_eq_true, indicator_of_notMem, add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u 0 ω) atTop (𝓝 (u 0 ω)))
  have hs (n : ℕ) := (Nat.find_spec (exists_past_time n t)).resolve_left ht
  have hdist : Tendsto (fun n ↦ TopologicalSpace.denseSeq ℝ≥0 (index n t)) atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (hs n).2.le)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := (hu ω).continuousAt.tendsto.comp hdist
  convert h using 1
  ext n
  have hn : t ∈ Ioi (TopologicalSpace.denseSeq ℝ≥0 (index n t)) := (hs n).1
  have h0 : t ∉ ({0} : Set ℝ≥0) := ht
  simp only [approx, sample, indicator_of_notMem h0, indicator_of_mem hn, zero_add,
    Function.comp_apply]

/-- Every actual normed-space process with continuous paths and strongly adapted sections
is strongly predictable on the original filtration. -/
theorem stronglyPredictable_of_continuous (u : ℝ≥0 → Ω → E)
    (hu : StronglyAdapted 𝓕 u) (hc : ∀ ω, Continuous (fun t ↦ u t ω)) :
    IsStronglyPredictable 𝓕 u := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  apply stronglyMeasurable_of_tendsto atTop (f := fun n (p : ℝ≥0 × Ω) ↦ approx u n p.1 p.2)
    (fun n ↦ predictable_approx 𝓕 u hu n)
  exact tendsto_pi_nhds.mpr (fun p ↦ tendsto_approx u hc p.1 p.2)

end BCCK.ContinuousAdaptedPredictable
