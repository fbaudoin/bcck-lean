module
public import BCCK.LocallyPredictableIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Actual deterministic temporal L² classes as conventional predictable data

A chosen genuinely strongly measurable temporal representative lifts through
the predictable time projection. Original positive time and probability are
retained; no predictability premise is supplied for these deterministic fields.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.DeterministicPredictableField
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [CompleteSpace H] in
/-- The actual time coordinate is measurable for the conventional predictable sigma algebra. -/
theorem measurable_time : @Measurable (ℝ≥0 × IsonormalConstruction.Sample ι) ℝ≥0
    (PredictableSigma.sigma basis) inferInstance Prod.fst := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  apply measurable_of_Ioi
  intro t
  convert measurableSet_predictable_Ioi_prod (𝓕 := PredictableSigma.filtration basis)
    (i := t) MeasurableSet.univ using 1
  ext q
  simp

/-- Actual chosen temporal representative, independent of the original Gaussian sample. -/
def process (g : TemporalNoise.Space H) (q : ℝ≥0 × IsonormalConstruction.Sample ι) : H := g (q.1 : ℝ)

omit [CompleteSpace H] in
/-- Conventional strong predictability is proved from the genuine temporal representative. -/
theorem stronglyMeasurable_process (g : TemporalNoise.Space H) :
    StronglyMeasurable[PredictableSigma.sigma basis] (process (ι := ι) g) :=
  (Lp.stronglyMeasurable g).comp_measurable (NNReal.continuous_coe.measurable.comp (measurable_time basis))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Positive-real-time pullback is exactly the original temporal representative a.e. -/
theorem process_lift_ae (g : TemporalNoise.Space H) :
    (fun q => process (ι := ι) g (PredictableSigma.lift q)) =ᵐ[PredictableSigma.physicalMeasure]
      (fun q : ℝ × IsonormalConstruction.Sample ι => g q.1) := by
  have hpos : ∀ᵐ q : ℝ × IsonormalConstruction.Sample ι ∂PredictableSigma.physicalMeasure, 0 < q.1 := by
    rw [PredictableSigma.physicalMeasure, TemporalNoise.timeMeasure, Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
    exact hq.1
  filter_upwards [hpos] with q hq
  simp only [process, PredictableSigma.lift, Real.coe_toNNReal q.1 hq.le]

omit [CompleteSpace H] in
/-- Every actual temporal L² vector gives genuine original-measure conventional predictable L² data. -/
theorem memLp_process (g : TemporalNoise.Space H) :
    MemLp (m0 := PredictableSigma.sigma basis) (process (ι := ι) g) 2 (PredictableSigma.measure basis) := by
  have hc : MemLp (fun q => process (ι := ι) g (PredictableSigma.lift q)) 2 PredictableSigma.physicalMeasure :=
    ((Lp.memLp g).comp_measurePreserving
      (measurePreserving_fst (μ := TemporalNoise.timeMeasure) (ν := IsonormalConstruction.law ι))).ae_eq
      (process_lift_ae (ι := ι) g).symm
  change eLpNorm (process (ι := ι) g) 2 (PredictableSigma.measure basis) < ∞
  rw [← eLpNorm_comp_measurePreserving (stronglyMeasurable_process basis g).aestronglyMeasurable
    (PredictableSigma.measurePreserving_lift basis)]
  exact hc

/-- Genuine finite-horizon stochastic integration of the deterministic temporal representative. -/
def value (g : TemporalNoise.Space H) (t : ℝ≥0) : Lp ℝ 2 (IsonormalConstruction.law ι) :=
  LocallyPredictableIntegral.value basis (process (ι := ι) g) t
    ((memLp_process basis g).mono_measure Measure.restrict_le_self)

/-- Its actual stochastic value has the exact original finite-time temporal energy. -/
theorem value_energy (g : TemporalNoise.Space H) (t : ℝ≥0) :
    (∫ ω, value basis g t ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), ‖g r‖ ^ 2 := by
  rw [value, LocallyPredictableIntegral.value_energy_time]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [process, Real.coe_toNNReal r hr.1.le, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The actual chosen stochastic value is measurable in the constructed completed natural past. -/
theorem measurable_value (g : TemporalNoise.Space H) (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)]
      (value basis g t : IsonormalConstruction.Sample ι → ℝ) :=
  LocallyPredictableIntegral.measurable_value basis (process (ι := ι) g) t
    ((memLp_process basis g).mono_measure Measure.restrict_le_self)

end BCCK.DeterministicPredictableField
