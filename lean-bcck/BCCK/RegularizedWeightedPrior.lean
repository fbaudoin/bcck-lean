module

public import BCCK.ChronologicalRegularizedCreation

/-! # Weighted stochastic prior coefficients after deterministic spatial regularization -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.RegularizedWeightedPrior

variable {H A Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace A] [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (S : H →L[ℝ] H)
  (n : ℕ)

local notation "O" => GivenChronologicalCreation.orderedIntegral D basis n
local notation "F" => ChronologicalSpatialContraction.kernel S D basis n
local notation "Q" => TensorContractionPower.symmetric (TemporalContractionLift.operator S) n
local notation "I" => HilbertWienerTransport.integral D basis n
local notation "W" => HilbertWienerTransport.Kernel H n
local notation "K" => GivenChronologicalCreation.Kernel D basis n

/-- Bounded deterministic prior transport preserves strong measurability of the genuine
noise family in every original parameter. -/
theorem stronglyMeasurable_kernel (g : A → K) (k : A → W)
    (hg : StronglyMeasurable g) (hk : ∀ a, O (g a) = I (k a)) :
    StronglyMeasurable (fun a ↦ I (Q (k a))) := by
  have hm : StronglyMeasurable (fun a ↦ O (F (g a))) :=
    ((O).continuous.comp (F).continuous).comp_stronglyMeasurable hg
  have he : (fun a ↦ O (F (g a))) = (fun a ↦ I (Q (k a))) :=
    funext (fun a ↦ ChronologicalRegularizedCreation.orderedIntegral_smoothed D basis S n
      (g a) (k a) (hk a))
  exact he ▸ hm

/-- The genuine original regularized prior combination commutes with weighted Bochner integration. -/
theorem orderedIntegral_weighted (μ : Measure A) (g : A → K) (k : A → W) (w : A → ℝ)
    (hg : Integrable (fun a ↦ w a • g a) μ) (hk : ∀ a, O (g a) = I (k a)) :
    O (F (∫ a, w a • g a ∂μ)) = ∫ a, w a • I (Q (k a)) ∂μ := by
  let L := (O).toContinuousLinearMap.comp F
  refine (L.integral_comp_comm hg).symm.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro a
  exact (L.map_smul _ _).trans (congrArg (w a • ·)
    (ChronologicalRegularizedCreation.orderedIntegral_smoothed D basis S n (g a) (k a) (hk a)))

end BCCK.RegularizedWeightedPrior
