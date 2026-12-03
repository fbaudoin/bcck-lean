module

public import BCCK.AdaptedPredictableApproximation
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! # A genuine predictable representative of the original adapted local-energy class

Backward averages are actual predictable processes. Banach-valued Lebesgue
differentiation identifies their selected limit with the original field under
the original positive-time/sample product measure. Fixed-time modification is
not claimed.
-/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.AdaptedPredictableVersion
open AdaptedPredictableApproximation
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (u : ℝ≥0 → Ω → E)
  (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsComplete]

omit [μ.IsComplete] in
/-- On the actual original good sample event, backward averages recover the field a.e. in positive time. -/
theorem ae_ae_tendsto_average
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) :
    ∀ᵐ ω ∂μ, ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n ↦ average u n r.toNNReal ω) atTop (𝓝 (u r.toNNReal ω)) := by
  filter_upwards [AdaptedTimePrimitive.ae_good μ u hloc] with ω hω
  have hldt := BackwardTimeAverage.ae_tendsto_backward (fun r ↦ zeroExtend u r ω)
    (locallyIntegrable_zeroExtend u ω hω)
  filter_upwards [ae_restrict_of_ae hldt, ae_restrict_mem measurableSet_Ioi] with r hr hpos
  simp_rw [integral_zeroExtend] at hr
  simpa only [average, AdaptedTimePrimitive.process, hω, ite_true, pastTime,
    Real.coe_toNNReal r hpos.le, zeroExtend, indicator_of_mem hpos] using hr

omit [CompleteSpace E] in
/-- Joint original-product strong measurability of the actual quotient sequence. -/
theorem stronglyMeasurable_average
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) (n : ℕ) :
    StronglyMeasurable (fun p : ℝ × Ω ↦ average u n p.1.toNNReal p.2) := by
  have hp := AdaptedTimePrimitive.stronglyMeasurable_process μ u hu hloc
  have htime : Measurable (fun p : ℝ × Ω ↦ (p.1.toNNReal, p.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  exact ((hp.comp_measurable htime).sub (hp.comp_measurable
    (((continuous_pastTime n).measurable.comp (continuous_real_toNNReal.measurable.comp measurable_fst)).prodMk
      measurable_snd))).const_smul _

/-- The original positive-time/product-measure limit, with no global energy assumption. -/
theorem ae_tendsto_average
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) :
    ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod μ,
      Tendsto (fun n ↦ average u n p.1.toNNReal p.2) atTop (𝓝 (u p.1.toNNReal p.2)) := by
  have hm : MeasurableSet {p : ℝ × Ω |
      Tendsto (fun n ↦ average u n p.1.toNNReal p.2) atTop (𝓝 (u p.1.toNNReal p.2))} := by
    have he : {p : ℝ × Ω |
        Tendsto (fun n ↦ average u n p.1.toNNReal p.2) atTop (𝓝 (u p.1.toNNReal p.2))} =
        {p | Tendsto (fun n ↦ ‖average u n p.1.toNNReal p.2 - u p.1.toNNReal p.2‖) atTop (𝓝 (0 : ℝ))} := by
      ext p
      exact tendsto_iff_norm_sub_tendsto_zero
    rw [he]
    exact measurableSet_tendsto (𝓝 (0 : ℝ)) (fun n ↦
      ((stronglyMeasurable_average u μ hu hloc n).sub hu).norm.measurable)
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  exact (Measure.ae_ae_comm hm).mpr (ae_ae_tendsto_average u μ hloc)

/-- Actual selected backward-average limit. -/
def version (t : ℝ≥0) (ω : Ω) : E := limUnder atTop (fun n ↦ average u n t ω)

/-- Exact equality of original positive-time/sample classes, without fixed-time modification claims. -/
theorem version_ae
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) :
    (fun p : ℝ × Ω ↦ version u p.1.toNNReal p.2) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod μ]
      (fun p ↦ u p.1.toNNReal p.2) := by
  filter_upwards [ae_tendsto_average u μ hu hloc] with p hp
  exact hp.limUnder_eq

/-- The actual representative retains every original finite-horizon L² energy class. -/
theorem memLp_version
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) (t : ℝ≥0) :
    MemLp (fun p : ℝ × Ω ↦ version u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ) := by
  have hle : (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod μ ≤
      (volume.restrict (Ioi (0 : ℝ))).prod μ :=
    Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  exact (memLp_congr_ae ((version_ae u μ hu hloc).filter_mono (ae_mono hle))).mpr (hloc t)

variable (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsComplete μ]

/-- The actual original-class representative is strongly predictable. -/
theorem stronglyPredictable_version [MeasurableSpace E] [BorelSpace E]
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) : IsStronglyPredictable 𝓕 (version u) :=
  by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact StronglyMeasurable.limUnder (fun n ↦ stronglyPredictable_average u μ 𝓕 hu ha hloc n)

/-- Exact original product-class predictable representative for locally L² adapted Banach-valued fields. -/
theorem exists_predictable_version [MeasurableSpace E] [BorelSpace E]
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (ha : StronglyAdapted 𝓕 u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ)) :
    ∃ v : ℝ≥0 → Ω → E, IsStronglyPredictable 𝓕 v ∧
      (fun p : ℝ × Ω ↦ v p.1.toNNReal p.2) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod μ]
        (fun p ↦ u p.1.toNNReal p.2) ∧
      ∀ t : ℝ≥0, MemLp (fun p : ℝ × Ω ↦ v p.1.toNNReal p.2) 2
        ((volume.restrict (Ioc (0 : ℝ) t)).prod μ) :=
  ⟨version u, stronglyPredictable_version u μ 𝓕 hu ha hloc, version_ae u μ hu hloc,
    memLp_version u μ hu hloc⟩

end BCCK.AdaptedPredictableVersion
