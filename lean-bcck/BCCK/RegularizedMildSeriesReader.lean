module

public import BCCK.ChronologicalRegularizedCreation
public import BCCK.ChronologicalPrefixSections

/-! # Exact parameterwise reader of the original regularized predictable series -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section

namespace BCCK.RegularizedMildSeriesReader

/-- The identity spatial realization gives the ordinary white prior sections. -/
theorem white_sections_identity {X K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (μ : Measure X) (w : Completion (Lp ℝ 2 μ ⊗[ℝ] K)) :
    IsometricSpatialPriorRows.sections μ LinearIsometry.id w = WhiteSpatialPriorRows.sections μ w := by
  refine Completion.induction_on w
    (isClosed_eq (IsometricSpatialPriorRows.sections μ LinearIsometry.id).continuous
      (WhiteSpatialPriorRows.sections μ).continuous) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v h =>
    exact (IsometricSpatialPriorRows.sections_tmul μ LinearIsometry.id v h).trans
      (WhiteSpatialPriorRows.sections_tmul μ v h).symm
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb

variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (S : H →L[ℝ] H)

local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "L" => GivenSpatialTimeSections.lift μ J D basis
local notation "S₀" => ChronologicalPrefixSmoothing.kernel S D basis
local notation "Read" => GivenSpatialTimeSections.read μ J D
local notation "Target" => GivenChronologicalCreation.Target D
local notation "C" => ChronologicalRegularizedCreation.coefficient D basis S

/-- The canonical reader takes the same genuinely predictable infinite coefficient sum. -/
theorem read_ae_of_hasSum (hS : ‖S‖ ≤ 1) (h : (n : ℕ) → K (n + 1))
    (hh : Summable (fun n ↦ ‖h n‖ ^ 2)) (v : ℝ≥0 × X → Lp ℝ 2 P)
    (hv : ∀ᵐ q ∂Measure.prod T μ, HasSum (fun n ↦ L n (S₀ n (h n)) q) (v q)) :
    Read (C h).val =ᵐ[Measure.prod T μ] v := by
  let R := (Read).toContinuousLinearMap.comp (Target).subtypeL
  have hsum := (ChronologicalRegularizedCreation.summable_coefficient D basis S hS h hh).hasSum
  have hR : HasSum (fun n ↦ L n (S₀ n (h n))) (Read (C h).val) := R.hasSum hsum
  exact L2SectionLimit.ae_eq_of_hasSum _ _ _ _ hR hv

end BCCK.RegularizedMildSeriesReader
