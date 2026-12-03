module
public import BCCK.GivenPredictableIntegral
public import BCCK.AdaptedPredictableVersion
public import BCCK.DeterministicTimeRepair

/-! # Actual adapted Ito integration for the given original isonormal noise

Original joint strong measurability, a.e.-time coarse adaptation and actual
positive-real-time L² derive conventional predictability on the SAME Ω/P.
No every-time sample L², H separability or supplied predictable field is used.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenAdaptedIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

variable (u : ℝ≥0 → Ω → H)
  (hu : StronglyMeasurable (fun q : ℝ × Ω => u q.1.toNNReal q.2))
  (ha : ∀ᵐ r ∂TemporalNoise.timeMeasure,
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hLp : MemLp (fun q : ℝ × Ω => u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P))

/-- The actual deterministic null-time repair in the original source past. -/
def repaired : ℝ≥0 → Ω → H := DeterministicTimeRepair.repair D.filtration u

include hu in
omit [CompleteSpace H] in
/-- Joint strong measurability survives the actual repair. -/
theorem stronglyMeasurable_repaired :
    StronglyMeasurable (fun q : ℝ × Ω => repaired D u q.1.toNNReal q.2) :=
  DeterministicTimeRepair.stronglyMeasurable_repair D.filtration u hu

omit [CompleteSpace H] in
/-- The repaired field is literally strongly adapted at every time. -/
theorem stronglyAdapted_repaired : StronglyAdapted D.filtration (repaired D u) :=
  DeterministicTimeRepair.stronglyAdapted_repair D.filtration u

include hu ha in
omit [CompleteSpace H] in
/-- The repair retains the original positive-time/sample class. -/
theorem repaired_ae : (fun q : ℝ × Ω => repaired D u q.1.toNNReal q.2)
    =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q => u q.1.toNNReal q.2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact DeterministicTimeRepair.repair_ae D.filtration u P hu ha

include hu ha hLp in
omit [CompleteSpace H] in
/-- Genuine original local energies follow from the original global L² class. -/
theorem memLp_repaired_local (t : ℝ≥0) :
    MemLp (fun q : ℝ × Ω => repaired D u q.1.toNNReal q.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (hLp.ae_eq (repaired_ae D u hu ha).symm).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)

/-- Actual backward-average predictable representative of the original adapted class. -/
def representative : ℝ≥0 → Ω → H := AdaptedPredictableVersion.version (repaired D u)

include hu ha hLp in
/-- Conventional predictability is derived from actual adaptation and original local energies. -/
theorem stronglyPredictable_representative : IsStronglyPredictable D.filtration (representative D u) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  borelize H
  exact AdaptedPredictableVersion.stronglyPredictable_version (repaired D u) P D.filtration
    (stronglyMeasurable_repaired D u hu) (stronglyAdapted_repaired D u)
    (memLp_repaired_local D u hu ha hLp)

include hu ha hLp in
/-- Exact original positive-real-time class agreement, with no fixed-time modification assertion. -/
theorem representative_ae :
    (fun q : ℝ × Ω => representative D u q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q => u q.1.toNNReal q.2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (AdaptedPredictableVersion.version_ae (repaired D u) P (stronglyMeasurable_repaired D u hu)
    (memLp_repaired_local D u hu ha hLp)).trans (repaired_ae D u hu ha)

include D in
omit [CompleteSpace H] [P.IsComplete] in
/-- Original positive time and original nonnegative time/sample measures are genuinely intertwined. -/
theorem measurePreserving_time : MeasurePreserving
    (fun q : ℝ≥0 × Ω => ((q.1 : ℝ), q.2))
    (PAM.HilbertStepEnergy.timeMeasure.prod P) (TemporalNoise.timeMeasure.prod P) :=
by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact PositiveTimeL2Equivalence.measurePreserving_coe.prod (MeasurePreserving.id P)

include hu ha hLp in
/-- The actual predictable representative has genuine original nonnegative-time product L². -/
theorem memLp_representative : MemLp (Function.uncurry (representative D u)) 2
    (PAM.HilbertStepEnergy.timeMeasure.prod P) := by
  have hm := (hLp.ae_eq (representative_ae D u hu ha hLp).symm).comp_measurePreserving (measurePreserving_time D)
  change MemLp (fun q : ℝ≥0 × Ω => representative D u ((q.1 : ℝ).toNNReal) q.2) 2 _ at hm
  have he : (fun q : ℝ≥0 × Ω => representative D u ((q.1 : ℝ).toNNReal) q.2) =
      Function.uncurry (representative D u) := by
    funext q
    rw [Real.toNNReal_coe]
    rfl
  rw [he] at hm
  exact hm

/-- The actual integral on the original Ω/P with predictability proved, not supplied. -/
def process : ℝ≥0 → Ω → ℝ := GivenPredictableIntegral.process D basis
  (Function.uncurry (representative D u)) (stronglyPredictable_representative D u hu ha hLp)
    (memLp_representative D u hu ha hLp)

/-- Every selected integral sample path is continuous. -/
theorem continuous_process (ω : Ω) : Continuous (fun t => process D basis u hu ha hLp t ω) :=
  GivenPredictableIntegral.continuous_process D basis _ _ _ ω

/-- Actual original joint measurability of the constructed integral. -/
theorem measurable_process : Measurable (Function.uncurry (process D basis u hu ha hLp)) :=
  GivenPredictableIntegral.measurable_process D basis _ _ _

/-- The integral is a genuine martingale in the original all-test completed source past. -/
theorem martingale_process : Martingale (process D basis u hu ha hLp) D.filtration P :=
  GivenPredictableIntegral.martingale_process D basis _ _ _

include D in
omit [CompleteSpace H] [P.IsComplete] in
/-- Exact finite-horizon transport retains the original real-time and original probability measures. -/
theorem measurePreserving_finite (t : ℝ≥0) : MeasurePreserving
    (fun q : ℝ≥0 × Ω => ((q.1 : ℝ), q.2))
    ((PAM.HilbertStepEnergy.timeMeasure.restrict (Ioc 0 t)).prod P)
    ((volume.restrict (Ioc (0 : ℝ) t)).prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hp := PositiveTimeL2Equivalence.measurePreserving_coe.restrict_preimage (measurableSet_Ioc (a := (0 : ℝ)) (b := (t : ℝ)))
  have hpre : NNReal.toReal ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by
    ext s
    simp only [mem_preimage, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
  have htarget : TemporalNoise.timeMeasure.restrict (Ioc (0 : ℝ) t) = volume.restrict (Ioc (0 : ℝ) t) := by
    rw [TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hm := hp.prod (MeasurePreserving.id P)
  rw [hpre, htarget] at hm
  have he : Prod.map NNReal.toReal (id : Ω → Ω) = (fun q : ℝ≥0 × Ω => ((q.1 : ℝ), q.2)) := by
    funext q
    rfl
  rw [he] at hm
  exact hm

/-- Exact Ito energy belongs to the ORIGINAL adapted field and ORIGINAL positive-real-time measure. -/
theorem process_energy (t : ℝ≥0) :
    (∫ ω, process D basis u hu ha hLp t ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ‖u q.1.toNNReal q.2‖ ^ 2 ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hNN := (memLp_representative D u hu ha hLp).mono_measure
    (Measure.prod_mono (Measure.restrict_le_self (s := Ioc 0 t)) le_rfl)
  have hiNN := (memLp_two_iff_integrable_sq_norm hNN.aestronglyMeasurable).mp hNN
  have he := GivenPredictableIntegral.process_energy D basis _
    (stronglyPredictable_representative D u hu ha hLp) (memLp_representative D u hu ha hLp) t
  refine he.trans (integral_prod _ hiNN).symm |>.trans ?_
  have hm := AdaptedPredictableVersion.stronglyMeasurable_average
    (repaired D u) P (stronglyMeasurable_repaired D u hu) (memLp_repaired_local D u hu ha hLp)
  have hrep : StronglyMeasurable (fun q : ℝ × Ω => representative D u q.1.toNNReal q.2) :=
    StronglyMeasurable.limUnder hm
  have hmp := measurePreserving_finite D t
  have hmeas : AEStronglyMeasurable (fun q : ℝ × Ω => ‖representative D u q.1.toNNReal q.2‖ ^ 2)
      (((PAM.HilbertStepEnergy.timeMeasure.restrict (Ioc 0 t)).prod P).map (fun q : ℝ≥0 × Ω => ((q.1 : ℝ), q.2))) := by
    rw [hmp.map_eq]
    exact (hrep.norm.pow 2).aestronglyMeasurable
  have ht := integral_map hmp.measurable.aemeasurable hmeas
  rw [hmp.map_eq] at ht
  have ht' : (∫ q : ℝ≥0 × Ω, ‖representative D u q.1 q.2‖ ^ 2
      ∂(PAM.HilbertStepEnergy.timeMeasure.restrict (Ioc 0 t)).prod P) =
      ∫ q : ℝ × Ω, ‖representative D u q.1.toNNReal q.2‖ ^ 2
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod P := by
    simpa only [Real.toNNReal_coe] using ht.symm
  refine ht'.trans ?_
  exact integral_congr_ae (((representative_ae D u hu ha hLp).filter_mono (ae_mono
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl))).fun_comp (fun v : H => ‖v‖ ^ 2))

end BCCK.GivenAdaptedIntegral
