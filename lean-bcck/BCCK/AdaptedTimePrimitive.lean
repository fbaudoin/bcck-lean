module

public import BCCK.AdaptedTimeIntegral
public import BCCK.ContinuousAdaptedPredictable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual continuous adapted time primitives of locally L² fields

The primitive uses the original restricted Lebesgue time and original sample
measure. A single full-measure event repairs entire paths. Adaptation is derived
from actual coarser time integration, not a smaller joint-product hypothesis.
-/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.AdaptedTimePrimitive
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsComplete]
  (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsComplete μ]
  (u : ℝ≥0 → Ω → E)

/-- The original raw vector time primitive on nonnegative times. -/
def raw (t : ℝ≥0) (ω : Ω) : E := ∫ r in Ioc (0 : ℝ) (t : ℝ), u r.toNNReal ω

/-- One actual event of local pathwise original time integrability. -/
def good : Set Ω := {ω | ∀ n : ℕ, IntegrableOn (fun r : ℝ ↦ u r.toNNReal ω) (Ioc 0 (n : ℝ)) volume}

omit [NormedSpace ℝ E] [CompleteSpace E] [μ.IsComplete] in
/-- Original finite-time product L² gives the single full-measure integrability event. -/
theorem ae_good
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) : ∀ᵐ ω ∂μ, ω ∈ good u := by
  apply ae_all_iff.mpr
  intro n
  exact ((hloc n).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).prod_left_ae

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Original ambient completeness makes the common full-measure event measurable. -/
theorem measurableSet_good
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) : MeasurableSet (good u) :=
  (measurableSet_of_null (ae_iff.mp (ae_good μ u hloc))).of_compl

omit mΩ [CompleteSpace E] in
/-- On the actual good event the raw primitive has a continuous whole path. -/
theorem continuous_raw (ω : Ω) (hω : ω ∈ good u) : Continuous (fun t ↦ raw u t ω) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  let f : ℝ → E := (Ioc (0 : ℝ) n).indicator (fun r ↦ u r.toNNReal ω)
  have hi : Integrable f volume := (hω n).integrable_indicator measurableSet_Ioc
  have hc : Continuous (fun r : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(r : ℝ), f s) :=
    (hi.continuous_primitive 0).comp NNReal.continuous_coe
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hn] with r hr
  apply Eq.trans (b := ∫ s in Ioc (0 : ℝ) (r : ℝ), f s) ?_
    (intervalIntegral.integral_of_le (f := f) (μ := volume) r.property).symm
  change (∫ s in Ioc (0 : ℝ) (r : ℝ), u s.toNNReal ω) = _
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  exact (indicator_of_mem (show s ∈ Ioc (0 : ℝ) n from ⟨hs.1, hs.2.trans hr.le⟩) (fun r : ℝ ↦ u r.toNNReal ω)).symm

omit [CompleteSpace E] in
/-- The actual raw primitive is jointly strongly measurable under the original product sigma algebra. -/
theorem stronglyMeasurable_raw
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) :
    StronglyMeasurable (Function.uncurry (raw u)) := by
  have hd : StronglyMeasurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ u p.2.toNNReal p.1.2) :=
    hu.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hs : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ | p.2 ∈ Ioc (0 : ℝ) (p.1.1 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)))
  have hm := (hd.indicator hs).integral_prod_right' (ν := volume)
  convert hm using 1
  funext p
  rw [Function.uncurry_apply_pair, raw, ← integral_indicator measurableSet_Ioc]
  rfl

omit [μ.IsComplete] [𝓕.IsComplete μ] in
/-- The actual primitive has original-past a.e. strong measurability at every time. -/
theorem raw_aestronglyMeasurable_past
    (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) (t : ℝ≥0) :
    AEStronglyMeasurable[𝓕 t] (raw u t) μ := by
  apply AdaptedTimeIntegral.aestronglyMeasurable (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) μ
    (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) (hloc t) (𝓕 t) (𝓕.le t)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact ((ha r.toNNReal).mono (𝓕.mono ((Real.toNNReal_le_iff_le_coe).mpr hr.2))).aestronglyMeasurable

/-- The actual continuous primitive, with one entire zero path on exceptional samples. -/
def process (t : ℝ≥0) (ω : Ω) : E := if ω ∈ good u then raw u t ω else 0

omit mΩ [CompleteSpace E] in
/-- Every repaired primitive path is genuinely continuous. -/
theorem continuous_process (ω : Ω) : Continuous (fun t ↦ process u t ω) := by
  by_cases hω : ω ∈ good u
  · simpa only [process, hω, ite_true] using continuous_raw u ω hω
  · simpa only [process, hω, ite_false] using (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (0 : E)))

omit [CompleteSpace E] in
/-- Original local energy proves actual joint strong measurability of the repaired primitive. -/
theorem stronglyMeasurable_process
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) :
    StronglyMeasurable (Function.uncurry (process u)) :=
  (stronglyMeasurable_raw u hu).ite ((measurableSet_good μ u hloc).preimage measurable_snd)
    stronglyMeasurable_const

omit [CompleteSpace E] [μ.IsComplete] in
/-- One common original sample event identifies the repair and original primitive at every time. -/
theorem process_ae_all
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) :
    ∀ᵐ ω ∂μ, ∀ t, process u t ω = raw u t ω := by
  filter_upwards [ae_good μ u hloc] with ω hω
  intro t
  simp only [process, hω, ite_true]

/-- Completed-past null augmentation gives actual strong adaptation of the same repaired primitive. -/
theorem stronglyAdapted_process [MeasurableSpace E] [BorelSpace E]
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) : StronglyAdapted 𝓕 (process u) := by
  intro t
  have hs : StronglyMeasurable (process u t) :=
    (stronglyMeasurable_process μ u hu hloc).comp_measurable measurable_prodMk_left
  have he : process u t =ᵐ[μ] raw u t := (process_ae_all μ u hloc).mono (fun _ h ↦ h t)
  have hm := (raw_aestronglyMeasurable_past μ 𝓕 u ha hloc t).congr he.symm
  have hstrict : Measurable[𝓕 t] (process u t) := by
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq
      (𝓕 := 𝓕) (μ := μ) (hm.measurable_mk hA)
    filter_upwards [hm.ae_eq_mk] with ω hω
    simp only [mem_preimage, hω]
  exact stronglyMeasurable_iff_measurable_separable.mpr ⟨hstrict, hs.isSeparable_range⟩

/-- The actual continuous original-data primitive is strongly predictable. -/
theorem stronglyPredictable_process [MeasurableSpace E] [BorelSpace E]
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) : IsStronglyPredictable 𝓕 (process u) :=
  ContinuousAdaptedPredictable.stronglyPredictable_of_continuous 𝓕 (process u)
    (stronglyAdapted_process μ 𝓕 u hu ha hloc) (continuous_process u)

end BCCK.AdaptedTimePrimitive
