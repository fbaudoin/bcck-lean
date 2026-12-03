module
public import BCCK.GivenAdaptedIntegral

/-! # Given-noise adapted integration from one original finite horizon

Only the original energy and coarse adaptation up to T are supplied. Actual
zero extension derives the global hypotheses of the constructed integral.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace BCCK.GivenFiniteAdaptedIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
variable (u : ℝ≥0 → Ω → H) (T : ℝ≥0)

/-- Literal terminal cutoff, with no assumptions about the future values. -/
def cutoff (t : ℝ≥0) (ω : Ω) : H := if t ≤ T then u t ω else 0

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Deterministic cutoff preserves actual original joint strong measurability. -/
theorem stronglyMeasurable_cutoff
    (hu : StronglyMeasurable (fun q : ℝ × Ω => u q.1.toNNReal q.2)) :
    StronglyMeasurable (fun q : ℝ × Ω => cutoff u T q.1.toNNReal q.2) :=
  hu.ite (measurableSet_le (continuous_real_toNNReal.measurable.comp measurable_fst) measurable_const)
    stronglyMeasurable_const

omit mΩ [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Exact original real-time indicator, including negative times later discarded by the source measure. -/
theorem cutoff_eq_indicator :
    (fun q : ℝ × Ω => cutoff u T q.1.toNNReal q.2) =
      (Iic (T : ℝ) ×ˢ univ).indicator (fun q => u q.1.toNNReal q.2) := by
  funext q
  by_cases hq : q.1 ≤ T
  · simp only [cutoff, Real.toNNReal_le_iff_le_coe.mpr hq, ite_true,
      indicator_of_mem (show q ∈ Iic (T : ℝ) ×ˢ univ from ⟨hq, mem_univ _⟩)]
  · simp only [cutoff, show ¬q.1.toNNReal ≤ T from fun h => hq (Real.toNNReal_le_iff_le_coe.mp h),
      ite_false, indicator_of_notMem (show q ∉ Iic (T : ℝ) ×ˢ univ from fun h => hq h.1)]

omit [CompleteSpace H] [P.IsComplete] in
include D in
/-- One original finite energy gives global original positive-time L² after the genuine cutoff. -/
theorem memLp_cutoff
    (hT : MemLp (fun q : ℝ × Ω => u q.1.toNNReal q.2) 2 ((volume.restrict (Ioc (0 : ℝ) T)).prod P)) :
    MemLp (fun q : ℝ × Ω => cutoff u T q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [cutoff_eq_indicator]
  apply (memLp_indicator_iff_restrict (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet).mpr
  rw [← Measure.restrict_prod_eq_prod_univ, TemporalNoise.timeMeasure,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  exact hT

omit [CompleteSpace H] in
/-- A.e. adaptation is required only on the one original horizon, not at future times. -/
theorem adapted_cutoff
    (haT : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T),
      AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P) :
    ∀ᵐ r ∂TemporalNoise.timeMeasure,
      AEStronglyMeasurable[D.filtration r.toNNReal] (cutoff u T r.toNNReal) P := by
  have ht : TemporalNoise.timeMeasure.restrict (Iic (T : ℝ)) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have ha : ∀ᵐ r ∂TemporalNoise.timeMeasure.restrict (Iic (T : ℝ)),
      AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P := by
    rw [ht]
    exact haT
  filter_upwards [(ae_restrict_iff' measurableSet_Iic).mp ha] with r hr
  by_cases h : r.toNNReal ≤ T
  · have he : cutoff u T r.toNNReal = u r.toNNReal := by
      funext ω
      simp only [cutoff, ite_eq_left h]
    rw [he]
    exact hr (Real.toNNReal_le_iff_le_coe.mp h)
  · have he : cutoff u T r.toNNReal = (0 : Ω → H) := by
      funext ω
      simp only [cutoff, ite_eq_right h, Pi.zero_apply]
    rw [he]
    exact stronglyMeasurable_const.aestronglyMeasurable

variable
  (hu : StronglyMeasurable (fun q : ℝ × Ω => u q.1.toNNReal q.2))
  (haT : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T),
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hT : MemLp (fun q : ℝ × Ω => u q.1.toNNReal q.2) 2 ((volume.restrict (Ioc (0 : ℝ) T)).prod P))

/-- Actual continuous adapted integral built from ONLY the one original horizon. -/
def process : ℝ≥0 → Ω → ℝ := GivenAdaptedIntegral.process D basis (cutoff u T)
  (stronglyMeasurable_cutoff u T hu) (adapted_cutoff D u T haT) (memLp_cutoff D u T hT)

/-- Every selected sample path is continuous without any future energy premise. -/
theorem continuous_process (ω : Ω) : Continuous (fun t => process D basis u T hu haT hT t ω) :=
  GivenAdaptedIntegral.continuous_process D basis _ _ _ _ ω

/-- The constructed finite-horizon integral is a genuine source-filtration martingale. -/
theorem martingale_process : Martingale (process D basis u T hu haT hT) D.filtration P :=
  GivenAdaptedIntegral.martingale_process D basis _ _ _ _

/-- Exact original-field Ito energy at every time up to the supplied horizon. -/
theorem process_energy (t : ℝ≥0) (htT : t ≤ T) :
    (∫ ω, process D basis u T hu haT hT t ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ‖u q.1.toNNReal q.2‖ ^ 2 ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  refine (GivenAdaptedIntegral.process_energy D basis (cutoff u T)
    (stronglyMeasurable_cutoff u T hu) (adapted_cutoff D u T haT) (memLp_cutoff D u T hT) t).trans ?_
  apply integral_congr_ae
  have ha : ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P, q.1 ∈ Ioc (0 : ℝ) t :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact Eventually.of_forall (fun _ => hr))
  filter_upwards [ha] with q hq
  have hqt : q.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr
    (hq.2.trans (show (t : ℝ) ≤ T from htT))
  simp only [cutoff, ite_eq_left hqt]

end BCCK.GivenFiniteAdaptedIntegral
