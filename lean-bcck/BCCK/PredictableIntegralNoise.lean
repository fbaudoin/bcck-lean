module
public import BCCK.GivenChronologicalCreation
public import BCCK.GivenNoiseSigma
/-! # Actual original predictable integrals retain original noise information

Literal elementary coefficients are measurable in the completed natural past.
Its inclusion in completed full-noise information and genuine elementary L²
approximation prove noise measurability of EVERY original predictable integral.
Ambient unrelated randomness is not assumed to have a chaos expansion.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal Topology
noncomputable section
namespace BCCK.PredictableIntegralNoise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "M" => PAM.WienerChaosCompleteness.noiseSigma N

omit [P.IsComplete] in
/-- The original raw natural past is contained in actual full interval-noise information. -/
theorem natural_le (a : ℝ≥0) : PAM.SpatialNoiseFiltration.natural (N).W (N).measurable a ≤ M := by
  change MeasurableSpace.comap _ MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.comap_process_pi]
  apply iSup_le
  intro q
  exact (PAM.WienerChaosCompleteness.measurable_noise N q.1.1 q.1.2).comap_le

/-- Original completed pasts lie in the actual completed full-noise sigma algebra. -/
theorem completedPast_le (a : ℝ≥0) :
    PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P a ≤
      PAM.IndependenceCompletion.augment M P :=
  PAM.IndependenceCompletion.augment_mono (natural_le D a)

/-- Every original elementary increment product is completed-noise measurable. -/
theorem atom_measurable (A : PAM.IntrinsicSimpleIntegral.Atom N) :
    Measurable[PAM.IndependenceCompletion.augment M P]
      (PAM.IntrinsicSimpleIntegral.atomIntegral N A) := by
  exact (A.measurable.mono (completedPast_le D A.left) le_rfl).mul
    (((PAM.WienerChaosCompleteness.measurable_noise N A.right A.site).mono
      (PAM.IndependenceCompletion.le_augment M) le_rfl).sub
      ((PAM.WienerChaosCompleteness.measurable_noise N A.left A.site).mono
        (PAM.IndependenceCompletion.le_augment M) le_rfl))

/-- Every actual finite elementary integral retains completed-noise measurability. -/
theorem raw_measurable (r : PAM.IntrinsicSimpleIntegral.Raw N) :
    Measurable[PAM.IndependenceCompletion.augment M P]
      (PAM.IntrinsicSimpleIntegral.rawIntegralMap N r) := by
  classical
  unfold PAM.IntrinsicSimpleIntegral.rawIntegralMap
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  change Measurable[PAM.IndependenceCompletion.augment M P] (fun ω ↦ (∑ A ∈ r.support, r A •
    PAM.IntrinsicSimpleIntegral.atomIntegral N A) ω)
  simp only [Finset.sum_apply]
  exact Finset.measurable_sum r.support (fun A _ ↦ (atom_measurable D A).const_smul (r A))

/-- Removing the genuine null augmentation retains the actual elementary L² class. -/
theorem raw_mem (r : PAM.IntrinsicSimpleIntegral.Raw N) :
    PAM.IntrinsicSimpleIntegral.integralMap N r ∈ lpMeas ℝ ℝ M 2 P := by
  rw [← GivenNoiseSigma.lpMeas_augment_eq M (GivenNoiseSigma.indexedSigma_le D)]
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact (raw_measurable D r).aestronglyMeasurable.congr
    (PAM.IntrinsicSimpleIntegral.integralMap_ae_eq N r).symm

/-- EVERY original full predictable integral is an actual original noise L² class. -/
theorem integral_mem (u : GivenChronologicalCreation.Target D) :
    GivenChronologicalCreation.integral D basis u ∈ lpMeas ℝ ℝ M 2 P := by
  obtain ⟨r, _, hi⟩ := PAM.FullPredictableIntegral.exists_raw_approximation G N
    ((GivenChronologicalCreation.predictableEquivalence D basis).symm u)
  exact (isClosed_aestronglyMeasurable (GivenNoiseSigma.indexedSigma_le D)).mem_of_tendsto hi
    (Filter.Eventually.of_forall (fun n ↦ raw_mem D (r n)))

/-- EVERY original full predictable integral is centered under the SAME original law. -/
theorem integral_mean_zero (u : GivenChronologicalCreation.Target D) :
    (∫ ω, GivenChronologicalCreation.integral D basis u ω ∂P) = 0 :=
  PAM.FullPredictableIntegral.integral_mean_zero G N _

end BCCK.PredictableIntegralNoise
