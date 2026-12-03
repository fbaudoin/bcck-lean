module

public import BCCK.GivenChronologicalCreation

/-! # Scalar predictable classes along an original unit noise direction -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenPredictableDirection

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "Target" => GivenChronologicalCreation.Target D

/-- Sending a scalar to its coefficient in an original unit direction is isometric. -/
def unit (v : H) (hv : ‖v‖ = 1) : ℝ →ₗᵢ[ℝ] H where
  toLinearMap := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v
  norm_map' a := by simp [norm_smul, hv]

/-- The actual scalar predictable class acts in the same original noise along a unit vector. -/
def embed (v : H) (hv : ‖v‖ = 1) : Scalar →ₗᵢ[ℝ] Target where
  toFun f := ⟨PAM.TensorCompletion.mapLp ν (unit v hv) f.val,
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (((unit v hv).continuous.comp_aestronglyMeasurable
        (mem_lpMeas_iff_aestronglyMeasurable.mp f.property)).congr
          (PAM.TensorCompletion.mapLp_ae_eq ν (unit v hv) f.val).symm)⟩
  map_add' f g := Subtype.ext ((PAM.TensorCompletion.mapLp ν (unit v hv)).map_add f.val g.val)
  map_smul' a f := Subtype.ext ((PAM.TensorCompletion.mapLp ν (unit v hv)).map_smul a f.val)
  norm_map' f := (PAM.TensorCompletion.mapLp ν (unit v hv)).norm_map f.val

omit [CompleteSpace H] in
theorem embed_ae (v : H) (hv : ‖v‖ = 1) (f : Scalar) :
    (embed D v hv f).val =ᵐ[ν] fun q ↦ f.val q • v :=
  PAM.TensorCompletion.mapLp_ae_eq ν (unit v hv) f.val

end BCCK.GivenPredictableDirection
