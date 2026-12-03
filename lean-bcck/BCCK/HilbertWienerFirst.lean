module

public import BCCK.HilbertNoisePresentation
public import BCCK.PositiveTimeL2Equivalence
public import PAM.OrderedWienerIsonormal
public import PAM.TensorCompletion

/-! # Exact original time-Hilbert correspondence for generic Wiener integrals

The auxiliary presentation is proved equivalent to the original temporal
Hilbert space on its original positive-time measure. Original interval noise
must be retained, rather than postulating a different isonormal map.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.HilbertWienerFirst
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => ContinuousHilbertNoise.indexedNoise basis
local notation "E" => HilbertNoisePresentation.equivalence basis

/-- The actual original spatial test vector is retained exactly by the presentation. -/
theorem realization_vector (v : H) :
    HilbertNoisePresentation.realization basis (PAM.CoordinateNoiseIntegral.vector G N v) = v := by
  rw [PAM.CoordinateNoiseIntegral.vector, HilbertNoisePresentation.realization_embed,
    HilbertNoisePresentation.mass_eq_one, inv_one]
  change (Finsupp.single v (1 : ℝ)).sum (fun v a ↦ a • v) = v
  simp

/-- Actual pointwise Hilbert isometry on original nonnegative-time L². -/
def spatialMap : PAM.OrderedWienerFirst.Domain G N →ₗᵢ[ℝ]
    Lp H 2 PAM.HilbertStepEnergy.timeMeasure :=
  PAM.TensorCompletion.mapLp PAM.HilbertStepEnergy.timeMeasure (E).toLinearIsometry

/-- Genuine inverse pointwise map on that same original measure. -/
def spatialInverse : Lp H 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
    PAM.OrderedWienerFirst.Domain G N :=
  PAM.TensorCompletion.mapLp PAM.HilbertStepEnergy.timeMeasure (E).symm.toLinearIsometry

/-- The pointwise maps really recover the original nonnegative-time class. -/
theorem spatialMap_inverse (g : Lp H 2 PAM.HilbertStepEnergy.timeMeasure) :
    spatialMap basis (spatialInverse basis g) = g := by
  apply Lp.ext
  filter_upwards [PAM.TensorCompletion.mapLp_ae_eq PAM.HilbertStepEnergy.timeMeasure (E).toLinearIsometry
    (spatialInverse basis g), PAM.TensorCompletion.mapLp_ae_eq PAM.HilbertStepEnergy.timeMeasure
      (E).symm.toLinearIsometry g] with t ht hti
  change spatialMap basis (spatialInverse basis g) t = E (spatialInverse basis g t) at ht
  change spatialInverse basis g t = (E).symm (g t) at hti
  exact ht.trans ((congrArg E hti).trans ((E).apply_symm_apply (g t)))

/-- Onto spatial realization at every original nonnegative time. -/
def spatialEquivalence : PAM.OrderedWienerFirst.Domain G N ≃ₗᵢ[ℝ]
    Lp H 2 PAM.HilbertStepEnergy.timeMeasure :=
  LinearIsometryEquiv.ofSurjective (spatialMap basis)
    (fun g ↦ ⟨spatialInverse basis g, spatialMap_inverse basis g⟩)

/-- Full actual equivalence, including the proved change of original time measures. -/
def temporalEquivalence : PAM.OrderedWienerFirst.Domain G N ≃ₗᵢ[ℝ] TemporalNoise.Space H :=
  (spatialEquivalence basis).trans (PositiveTimeL2Equivalence.equivalence H)

/-- The full transport has its literal original vector-valued time representative. -/
theorem temporalEquivalence_ae (g : PAM.OrderedWienerFirst.Domain G N) :
    temporalEquivalence basis g =ᵐ[TemporalNoise.timeMeasure]
      (fun r : ℝ ↦ E (g r.toNNReal)) := by
  have hs := PositiveTimeL2Equivalence.measurePreserving_toNNReal.quasiMeasurePreserving.ae_eq_comp
    (PAM.TensorCompletion.mapLp_ae_eq PAM.HilbertStepEnergy.timeMeasure (E).toLinearIsometry g)
  filter_upwards [Lp.coeFn_compMeasurePreserving (spatialMap basis g)
    PositiveTimeL2Equivalence.measurePreserving_toNNReal, hs] with r hr hs
  exact hr.trans hs

/-- Every original chronological interval is retained by the actual onto transport. -/
theorem temporalEquivalence_cutoff (a b : ℝ≥0) (v : H) :
    temporalEquivalence basis (PAM.OrderedWienerFirst.cutoff G N a b v) =
      ElementaryTemporalIntegral.interval a b v := by
  apply Lp.ext
  have hc := PositiveTimeL2Equivalence.measurePreserving_toNNReal.quasiMeasurePreserving.ae_eq_comp
    (PAM.OrderedWienerFirst.cutoff_ae_eq G N a b v)
  filter_upwards [temporalEquivalence_ae basis (PAM.OrderedWienerFirst.cutoff G N a b v), hc,
    ElementaryTemporalIntegral.interval_ae a b v,
    ae_restrict_mem measurableSet_Ioi] with r hr hc hi hpos
  dsimp only [Function.comp_def] at hc
  rw [hr, hc, hi]
  have he : r.toNNReal ∈ Ioc a b ↔ r ∈ Ioc (a : ℝ) (b : ℝ) := by
    simp only [mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal r hpos.le]
  by_cases hs : r.toNNReal ∈ Ioc a b
  · rw [indicator_of_mem hs, indicator_of_mem (he.mp hs)]
    exact realization_vector basis v
  · rw [indicator_of_notMem hs, indicator_of_notMem (fun h ↦ hs (he.mpr h)), map_zero]

/-- The generic coordinate L² variable is the very same original interval noise. -/
theorem coordinate_noise_eq (t : ℝ≥0) (v : H) :
    PAM.CoordinateNoiseIntegral.noiseLp N t v =
      IsonormalConstruction.realization basis (ElementaryTemporalIntegral.interval 0 t v) := by
  apply Lp.ext
  exact PAM.CoordinateNoiseIntegral.noiseLp_ae_eq N t v

/-- The original first-noise map pulled back through the proved actual onto equivalence. -/
def pulledNoise : PAM.OrderedWienerFirst.Domain G N →ₗᵢ[ℝ]
    Lp ℝ 2 (IsonormalConstruction.law ι) :=
  (IsonormalConstruction.realization basis).comp (temporalEquivalence basis).toLinearIsometry

/-- Equality on every original coordinate interval, including empty intervals. -/
theorem integral_cutoff_eq (a b : ℝ≥0) (v : H) :
    PAM.OrderedWienerFirst.integral G N (PAM.OrderedWienerFirst.cutoff G N a b v) =
      pulledNoise basis (PAM.OrderedWienerFirst.cutoff G N a b v) := by
  by_cases hab : a ≤ b
  · change _ = IsonormalConstruction.realization basis
      (temporalEquivalence basis (PAM.OrderedWienerFirst.cutoff G N a b v))
    rw [temporalEquivalence_cutoff, PAM.OrderedWienerFirst.integral_cutoff G N a b hab,
      coordinate_noise_eq, coordinate_noise_eq, ← map_sub,
      PredictableRowIntegral.interval_split 0 a b (by positivity) hab v, add_sub_cancel_left]
  · have hz : PAM.OrderedWienerFirst.cutoff G N a b v = 0 := by
      unfold PAM.OrderedWienerFirst.cutoff
      simp only [Ioc_eq_empty_of_le (le_of_not_ge hab), indicatorConstLp_empty]
    rw [hz, map_zero, map_zero]

/-- Actual interval density identifies both first-noise maps on the entire original time Hilbert space. -/
theorem integral_eq_noise (g : PAM.OrderedWienerFirst.Domain G N) :
    PAM.OrderedWienerFirst.integral G N g =
      IsonormalConstruction.realization basis (temporalEquivalence basis g) := by
  let D : PAM.OrderedWienerFirst.Domain G N →L[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
    (PAM.OrderedWienerFirst.integral G N).toContinuousLinearMap - (pulledNoise basis).toContinuousLinearMap
  have hall : g ∈ D.ker := PAM.OrderedWienerDensity.mem_of_cutoffs G N D.ker D.isClosed_ker
    (fun a b v ↦ by
      change PAM.OrderedWienerFirst.integral G N (PAM.OrderedWienerFirst.cutoff G N a b v) -
        pulledNoise basis (PAM.OrderedWienerFirst.cutoff G N a b v) = 0
      exact sub_eq_zero.mpr (integral_cutoff_eq basis a b v)) g
  exact sub_eq_zero.mp hall

end BCCK.HilbertWienerFirst
