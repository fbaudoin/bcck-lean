module

public import BCCK.AdaptedPredictableVersion
public import BCCK.LocallyContinuousPredictableIntegral

/-! # The actual stochastic integral for adapted local-energy Hilbert fields

The original adapted field is replaced only within its original dt⊗P class.
The predictable representative is constructed by actual backward averages;
its original local energy is transported to the unchanged predictable measure
before applying the already constructed continuous stochastic integral.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace BCCK.AdaptedStochasticIntegral
open LocallyPredictableIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The actual source null augmentation supplies filtration completeness, with no new premise. -/
instance : (PredictableSigma.filtration basis).IsComplete (IsonormalConstruction.law ι) where
  measurableSet_of_null := fun {S} hS t ↦ TemporalNoise.measurableSet_filtration_of_null basis (t : ℝ) S hS

variable (u : ℝ≥0 → IsonormalConstruction.Sample ι → H)

/-- Actual canonical predictable representative from the original backward-average construction. -/
def representative : ℝ≥0 → IsonormalConstruction.Sample ι → H := AdaptedPredictableVersion.version u

/-- The constructed representative is strongly predictable in the actual original augmented filtration. -/
theorem stronglyPredictable_representative
    (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2))
    (ha : StronglyAdapted (PredictableSigma.filtration basis) u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι))) :
    IsStronglyPredictable (PredictableSigma.filtration basis) (representative u) := by
  borelize H
  exact AdaptedPredictableVersion.stronglyPredictable_version u (IsonormalConstruction.law ι)
    (PredictableSigma.filtration basis) hu ha hloc

/-- Exact original positive-time/probability class agreement, not a fixed-time modification assertion. -/
theorem representative_ae
    (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι))) :
    (fun p : ℝ × IsonormalConstruction.Sample ι ↦ representative u p.1.toNNReal p.2)
      =ᵐ[PredictableSigma.physicalMeasure] (fun p ↦ u p.1.toNNReal p.2) :=
  AdaptedPredictableVersion.version_ae u (IsonormalConstruction.law ι) hu hloc

/-- Actual finite-horizon predictable L² membership under the original pushforward measure. -/
theorem memLp_representative
    (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2))
    (ha : StronglyAdapted (PredictableSigma.filtration basis) u)
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι))) (t : ℝ≥0) :
    MemLp (m0 := PredictableSigma.sigma basis) (Function.uncurry (representative u)) 2
      ((PredictableSigma.measure basis).restrict (horizon t)) := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  have hp := (stronglyPredictable_representative basis u hu ha hloc).aestronglyMeasurable
    (μ := (PredictableSigma.measure basis).restrict (horizon t))
  have hm := (PredictableSigma.measurePreserving_lift basis).restrict_preimage (measurableSet_horizon basis t)
  have he : PredictableSigma.lift ⁻¹' horizon (ι := ι) t = Iic (t : ℝ) ×ˢ univ := by
    ext p
    simp only [horizon, mem_preimage, mem_compl_iff, mem_prod, mem_Ioi, mem_univ,
      and_true, PredictableSigma.lift, not_lt, Real.toNNReal_le_iff_le_coe, mem_Iic]
  rw [← hm.map_eq] at hp ⊢
  apply (memLp_map_measure_iff hp hm.measurable.aemeasurable).mpr
  have hmem := AdaptedPredictableVersion.memLp_version u (IsonormalConstruction.law ι) hu hloc t
  change MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ representative u p.1.toNNReal p.2) 2
    (PredictableSigma.physicalMeasure.restrict (PredictableSigma.lift ⁻¹' horizon t))
  rw [he, PredictableSigma.physicalMeasure, ← Measure.restrict_prod_eq_prod_univ,
    TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  exact hmem

/-- Actual class equality also holds under every original finite-horizon product measure. -/
theorem representative_ae_local
    (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2))
    (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι))) (t : ℝ≥0) :
    (fun p : ℝ × IsonormalConstruction.Sample ι ↦ representative u p.1.toNNReal p.2)
      =ᵐ[(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι)]
        (fun p ↦ u p.1.toNNReal p.2) :=
  (representative_ae u hu hloc).filter_mono (ae_mono
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl))

variable
  (hu : StronglyMeasurable (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2))
  (ha : StronglyAdapted (PredictableSigma.filtration basis) u)
  (hloc : ∀ t : ℝ≥0, MemLp (fun p : ℝ × IsonormalConstruction.Sample ι ↦ u p.1.toNNReal p.2) 2
    ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι)))

/-- The actual continuous stochastic integral of the original adapted local-energy field. -/
def process : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  LocallyContinuousPredictableIntegral.process basis (Function.uncurry (representative u))
    (memLp_representative basis u hu ha hloc)

/-- Every constructed integral sample path is continuous, with only local original energy. -/
theorem continuous_process (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ process basis u hu ha hloc t ω) :=
  LocallyContinuousPredictableIntegral.continuous_process basis _ _ ω

/-- The actual original-field integral is jointly measurable. -/
theorem measurable_process : Measurable (Function.uncurry (process basis u hu ha hloc)) :=
  LocallyContinuousPredictableIntegral.measurable_process basis _ _

/-- Its actual sections are measurable in the unchanged original completed natural past. -/
theorem measurable_process_past (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)] (process basis u hu ha hloc t) :=
  LocallyContinuousPredictableIntegral.measurable_process_past basis _ _ t

/-- The actual integral of the original adapted local-energy field is a genuine martingale. -/
theorem martingale_process : Martingale (process basis u hu ha hloc)
    (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  LocallyContinuousPredictableIntegral.martingale_process basis _ _

/-- Every actual finite-time integral remains square integrable under the original Gaussian law. -/
theorem memLp_process (t : ℝ≥0) : MemLp (process basis u hu ha hloc t) 2 (IsonormalConstruction.law ι) :=
  LocallyContinuousPredictableIntegral.memLp_process basis _ _ t

/-- The actual source-order energy identity uses the original adapted field itself. -/
theorem process_energy (t : ℝ≥0) :
    (∫ ω, process basis u hu ha hloc t ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), ‖u r.toNNReal ω‖ ^ 2) ∂IsonormalConstruction.law ι := by
  have hvi := LocallyPredictableIntegral.integrable_energy_time basis
    (Function.uncurry (representative u)) t (memLp_representative basis u hu ha hloc t)
  have hui := (memLp_two_iff_integrable_sq_norm (hloc t).aestronglyMeasurable).mp (hloc t)
  calc
    _ = ∫ ω, (∫ r in Ioc (0 : ℝ) (t : ℝ), ‖representative u r.toNNReal ω‖ ^ 2)
        ∂IsonormalConstruction.law ι :=
      LocallyContinuousPredictableIntegral.process_energy basis _ _ t
    _ = ∫ p : ℝ × IsonormalConstruction.Sample ι, ‖representative u p.1.toNNReal p.2‖ ^ 2
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι) :=
      (integral_integral_swap hvi).symm.trans (integral_prod _ hvi).symm
    _ = ∫ p : ℝ × IsonormalConstruction.Sample ι, ‖u p.1.toNNReal p.2‖ ^ 2
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι) :=
      integral_congr_ae ((representative_ae_local u hu hloc t).fun_comp (fun z : H ↦ ‖z‖ ^ 2))
    _ = _ := (integral_prod _ hui).trans (integral_integral_swap hui)

end BCCK.AdaptedStochasticIntegral
