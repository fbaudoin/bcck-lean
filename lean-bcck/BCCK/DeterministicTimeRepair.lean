module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Actual deterministic null-time repair of coarsely adapted fields

The time-varying past-measurability predicate is not assumed measurable. Its
null set of failures is covered by the actual measurable null hull. Removing
that deterministic time set gives literal strong adaptation at every time,
including zero, with the same original positive-time/sample class.
-/

@[expose] public section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.DeterministicTimeRepair
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
  (ℱ : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → Ω → E)

/-- Actual times at which the original section fails strong measurability in its original past. -/
def badTimes : Set ℝ := {r | ¬StronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal)}

/-- The actual measurable hull; no measurability of the time-varying past predicate is assumed. -/
def nullHull : Set ℝ := toMeasurable (volume.restrict (Ioi (0 : ℝ))) (badTimes ℱ u)

/-- Positive times outside that measurable hull. -/
def goodTimes : Set ℝ := Ioi (0 : ℝ) \ nullHull ℱ u

/-- The deterministic good-time set is genuinely measurable for original real time. -/
theorem measurableSet_goodTimes : MeasurableSet (goodTimes ℱ u) :=
  measurableSet_Ioi.diff (measurableSet_toMeasurable _ _)

/-- The same original field on good times and zero at every other time. -/
def repair (t : ℝ≥0) (ω : Ω) : E := if (t : ℝ) ∈ goodTimes ℱ u then u t ω else 0

/-- The repaired initial section is literally zero, with no assumption on the original initial field. -/
theorem repair_zero : repair ℱ u 0 = 0 := by
  funext ω
  simp only [repair, goodTimes, Set.mem_sdiff, mem_Ioi, NNReal.coe_zero, lt_self_iff_false,
    false_and, ite_false, Pi.zero_apply]

/-- Membership outside the hull really excludes every bad time. -/
theorem stronglyMeasurable_of_good (t : ℝ≥0) (ht : (t : ℝ) ∈ goodTimes ℱ u) :
    StronglyMeasurable[ℱ t] (u t) := by
  have hn : (t : ℝ) ∉ badTimes ℱ u := fun h ↦ ht.2 (subset_toMeasurable _ _ h)
  have hs : StronglyMeasurable[ℱ (t : ℝ).toNNReal] (u (t : ℝ).toNNReal) := not_not.mp hn
  have he : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  exact Eq.mp (congrArg (fun s : ℝ≥0 ↦ StronglyMeasurable[ℱ s] (u s)) he) hs

/-- Literal adaptation at every time, derived directly from the actual hull construction. -/
theorem stronglyAdapted_repair : StronglyAdapted ℱ (repair ℱ u) := by
  intro t
  change StronglyMeasurable[ℱ t] (fun ω ↦ if (t : ℝ) ∈ goodTimes ℱ u then u t ω else 0)
  by_cases ht : (t : ℝ) ∈ goodTimes ℱ u
  · simp only [ht, ite_true]
    exact stronglyMeasurable_of_good ℱ u t ht
  · simp only [ht, ite_false]
    exact stronglyMeasurable_const

/-- Actual joint strong measurability is preserved by the deterministic measurable time repair. -/
theorem stronglyMeasurable_repair
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) :
    StronglyMeasurable (fun p : ℝ × Ω ↦ repair ℱ u p.1.toNNReal p.2) := by
  have hm : MeasurableSet {p : ℝ × Ω | (p.1.toNNReal : ℝ) ∈ goodTimes ℱ u} :=
    (measurableSet_goodTimes ℱ u).preimage
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp measurable_fst)
  exact hu.ite hm stronglyMeasurable_const

variable (P : Measure Ω) [ℱ.IsComplete P]

/-- Actual ambient section strong measurability plus completed-past a.e. measurability gives strict past measurability. -/
theorem stronglyMeasurable_section
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2)) (t : ℝ≥0)
    (ha : AEStronglyMeasurable[ℱ t] (u t) P) : StronglyMeasurable[ℱ t] (u t) := by
  borelize E
  have hs : StronglyMeasurable (u t) := by
    have hbase := hu.comp_measurable (show Measurable (fun ω : Ω ↦ ((t : ℝ), ω)) from
      measurable_const.prodMk measurable_id)
    have he : ((fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) ∘ (fun ω : Ω ↦ ((t : ℝ), ω))) = u t := by
      funext ω
      simp only [Function.comp_apply, Real.toNNReal_coe]
    rw [he] at hbase
    exact hbase
  have hm : Measurable[ℱ t] (u t) := by
    intro A hA
    apply Filtration.IsComplete.measurableSet_of_ae_eq (𝓕 := ℱ) (μ := P) (ha.measurable_mk hA)
    filter_upwards [ha.ae_eq_mk] with ω hω
    simp only [mem_preimage, hω]
  exact stronglyMeasurable_iff_measurable_separable.mpr ⟨hm, hs.isSeparable_range⟩

/-- Only a.e. positive real times need be coarsely adapted for the entire bad-time set to be null. -/
theorem measure_badTimes
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (ha : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal) P) :
    (volume.restrict (Ioi (0 : ℝ))) (badTimes ℱ u) = 0 := by
  have hs : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∉ badTimes ℱ u := by
    filter_upwards [ha] with r hr
    exact not_not.mpr (stronglyMeasurable_section ℱ u P hu r.toNNReal hr)
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hs

/-- The actual measurable hull has zero original positive-time measure. -/
theorem measure_nullHull
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (ha : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal) P) :
    (volume.restrict (Ioi (0 : ℝ))) (nullHull ℱ u) = 0 := by
  rw [nullHull, measure_toMeasurable]
  exact measure_badTimes ℱ u P hu ha

/-- The measurable deterministic good-time set has full original positive-time measure. -/
theorem ae_goodTimes
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (ha : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal) P) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∈ goodTimes ℱ u := by
  have hn : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∉ nullHull ℱ u := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using measure_nullHull ℱ u P hu ha
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hn] with r hr hn
  exact ⟨hr, hn⟩

/-- One deterministic full-measure time set leaves all sample values unchanged simultaneously. -/
theorem repair_ae_time_all_samples
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (ha : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal) P) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ ω, repair ℱ u r.toNNReal ω = u r.toNNReal ω := by
  filter_upwards [ae_goodTimes ℱ u P hu ha] with r hr
  intro ω
  simp only [repair, Real.coe_toNNReal r hr.1.le, hr, ite_true]

variable [IsFiniteMeasure P]

/-- Exact original positive-time/sample class agreement for the actual deterministic repair. -/
theorem repair_ae
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (ha : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal) P) :
    (fun p : ℝ × Ω ↦ repair ℱ u p.1.toNNReal p.2) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod P]
      (fun p ↦ u p.1.toNNReal p.2) := by
  apply (Measure.ae_prod_iff_ae_ae
    (StronglyMeasurable.measurableSet_eq_fun (stronglyMeasurable_repair ℱ u hu) hu)).mpr
  filter_upwards [repair_ae_time_all_samples ℱ u P hu ha] with r hr
  exact Eventually.of_forall hr

/-- Every original finite-horizon L² condition is preserved, without requiring all-time sample L². -/
theorem memLp_repair_local
    (hu : StronglyMeasurable (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2))
    (ha : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), AEStronglyMeasurable[ℱ r.toNNReal] (u r.toNNReal) P)
    (t : ℝ≥0)
    (ht : MemLp (fun p : ℝ × Ω ↦ u p.1.toNNReal p.2) 2 ((volume.restrict (Ioc (0 : ℝ) t)).prod P)) :
    MemLp (fun p : ℝ × Ω ↦ repair ℱ u p.1.toNNReal p.2) 2 ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
  have hle : (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod P ≤
      (volume.restrict (Ioi (0 : ℝ))).prod P :=
    Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  exact (memLp_congr_ae ((repair_ae ℱ u P hu ha).filter_mono (ae_mono hle))).mpr ht

end BCCK.DeterministicTimeRepair
