module
public import BCCK.GivenChronologicalRows
public import BCCK.PositiveTimeFieldRealization

/-! # Actual deterministic last-time rows on original chronological rectangles

Original completed row values retain the original spatial vector and prior
chronological kernel. No stochastic heat-integrand identity is postulated.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.GivenRowRectangles
private theorem equivalence_indicator {E F A : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ν : Measure A) (J : E ≃ₗᵢ[ℝ] F) {u : Set A} (hu : MeasurableSet u) (hfin : ν u ≠ ∞) (v : E) :
    HilbertLpTransport.equivalence ν J (indicatorConstLp 2 hu hfin v) =
      indicatorConstLp 2 hu hfin (J v) :=
  PAM.TensorCompletion.mapLp_indicator ν J.toLinearIsometry hu hfin v


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data H Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "K" => GivenChronologicalCreation.Kernel D basis

local instance genericTensorBounded (n : ℕ) : IsBoundedSMul ℝ
    (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
      PAM.OrderedWienerCompletion.Hilbert G N n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E :=
    PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
      PAM.OrderedWienerCompletion.Hilbert G N n)

local instance genericValueNormedSpace (n : ℕ) : NormedSpace ℝ (PAM.OrderedWienerRows.Value G N n) :=
  Completion.instNormedSpace ℝ
    (PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
      PAM.OrderedWienerCompletion.Hilbert G N n)

local instance sourceTensorBounded (n : ℕ) : IsBoundedSMul ℝ (H ⊗[ℝ] K n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := H ⊗[ℝ] K n)

local instance sourceValueNormedSpace (n : ℕ) : NormedSpace ℝ (GivenChronologicalRows.Value D basis n) :=
  Completion.instNormedSpace ℝ (H ⊗[ℝ] K n)

/-- Literal last spatial vector tensored with its actual original prior rectangle kernel. -/
def rectangleValue (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    GivenChronologicalRows.Value D basis n :=
  ((r.site n ⊗ₜ[ℝ] GivenChronologicalCreation.kernelRectangle D basis n r : H ⊗[ℝ] K n) :
    GivenChronologicalRows.Value D basis n)

/-- Actual original value transport retains both literal rectangle factors. -/
theorem valueEquivalence_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    GivenChronologicalRows.valueEquivalence D basis n
      (((PAM.CoordinateNoiseIntegral.vector G N (r.site n) ⊗ₜ[ℝ]
        PAM.OrderedWienerCompletion.hilbertEquiv G N n (PAM.OrderedWienerRows.prefixKernel G N n r)) :
        _ ⊗[ℝ] _) : PAM.OrderedWienerRows.Value G N n) = rectangleValue D basis n r := by
  have hv : SE (PAM.CoordinateNoiseIntegral.vector G N (r.site n)) = r.site n :=
    HilbertWienerFirst.realization_vector basis (r.site n)
  have hp : GivenChronologicalRows.priorEquivalence D basis n
      (PAM.OrderedWienerCompletion.hilbertEquiv G N n (PAM.OrderedWienerRows.prefixKernel G N n r)) =
        GivenChronologicalCreation.kernelRectangle D basis n r := by
    change GivenChronologicalCreation.kernelEquivalence D basis n
      ((PAM.OrderedWienerCompletion.hilbertEquiv G N n).symm
        ((PAM.OrderedWienerCompletion.hilbertEquiv G N n)
          (PAM.OrderedWienerRows.prefixKernel G N n r))) = _
    rw [(PAM.OrderedWienerCompletion.hilbertEquiv G N n).symm_apply_apply]
    rfl
  rw [GivenChronologicalRows.valueEquivalence_tmul, hv, hp]
  rfl

/-- The ACTUAL completed original deterministic row retains every literal interval rectangle. -/
theorem row_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    GivenChronologicalRows.row D basis n (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r) =
      PositiveTimeFieldRealization.interval (r.left n) (r.right n) (rectangleValue D basis n r) := by
  have hk := (GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).symm_apply_apply
    (PAM.OrderedWienerRows.prefixKernel G N (n + 1) r)
  have hs : PAM.OrderedWienerRows.realize G N n
      (PAM.OrderedWienerRows.prefixKernel G N (n + 1) r) = PAM.OrderedWienerRows.step G N n r := by
    have h := PAM.OrderedWienerRows.realize_mk G N n (Finsupp.single r 1)
    simpa only [PAM.OrderedWienerRows.prefixKernel, PAM.OrderedWienerRows.raw,
      Finsupp.linearCombination_single, one_smul] using h
  have ht : GivenChronologicalRows.rowEquivalence D basis n (PAM.OrderedWienerRows.step G N n r) =
      PositiveTimeFieldRealization.interval (r.left n) (r.right n) (rectangleValue D basis n r) := by
    have h := equivalence_indicator
      (E := PAM.OrderedWienerRows.Value G N n) (F := GivenChronologicalRows.Value D basis n)
      PAM.HilbertStepEnergy.timeMeasure
      (GivenChronologicalRows.valueEquivalence D basis n)
      (measurableSet_Ioc (a := r.left n) (b := r.right n))
      (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      ((((PAM.CoordinateNoiseIntegral.vector G N (r.site n) ⊗ₜ[ℝ]
        PAM.OrderedWienerCompletion.hilbertEquiv G N n (PAM.OrderedWienerRows.prefixKernel G N n r)) :
        _ ⊗[ℝ] _) : PAM.OrderedWienerRows.Value G N n))
    have hv := valueEquivalence_rectangle D basis n r
    have he := congrArg (fun v : GivenChronologicalRows.Value D basis n ↦
      indicatorConstLp 2 (measurableSet_Ioc (a := r.left n) (b := r.right n))
        (by rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top) v) hv
    exact h.trans he
  exact (congrArg (fun g ↦ GivenChronologicalRows.rowEquivalence D basis n
    (PAM.OrderedWienerRows.realize G N n g)) hk).trans
      ((congrArg (GivenChronologicalRows.rowEquivalence D basis n) hs).trans ht)

end BCCK.GivenRowRectangles
