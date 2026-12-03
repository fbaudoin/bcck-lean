module
public import BCCK.TemporalNoise
public import BCCK.ScaledMeasureL2
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exact positive-time dilation on the original temporal noise space -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.TemporalNoiseDilation
local notation "dt" => TemporalNoise.timeMeasure

/-- Exact change of variables for the original positive-time Lebesgue measure. -/
theorem pushforward (a : ℝ) (ha : 0 < a) :
    Measure.map (MeasurableEquiv.mulLeft₀ a ha.ne').symm dt = ENNReal.ofReal a • dt := by
  let S := MeasurableEquiv.mulLeft₀ a ha.ne'
  have hfun : (S.symm : ℝ → ℝ) = fun t ↦ a⁻¹*t := rfl
  rw [show (MeasurableEquiv.mulLeft₀ a ha.ne').symm = S.symm from rfl, hfun]
  let f := fun t : ℝ ↦ a⁻¹*t
  have hf : Measurable f := measurable_const.mul measurable_id
  have hpre : f ⁻¹' Ioi 0 = Ioi 0 := by
    ext t
    exact mul_pos_iff_of_pos_left (inv_pos.mpr ha)
  have he := Measure.restrict_map (μ := volume) hf (measurableSet_Ioi (a := (0:ℝ)))
  rw [hpre] at he
  change (volume.restrict (Ioi 0)).map f = _
  rw [← he]
  change ((Measure.map (fun t : ℝ ↦ a⁻¹*t) volume).restrict (Ioi 0)) = _
  rw [Real.map_volume_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha,
    Measure.restrict_smul]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The actual temporal dilation is normalized by the square root of the time factor. -/
def isometry (a : ℝ) (ha : 0 < a) : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H :=
  ScaledMeasureL2.isometry dt (MeasurableEquiv.mulLeft₀ a ha.ne') (ENNReal.ofReal a)
    (pushforward a ha) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha).ne'

/-- The completed real-time action agrees with the literal rescaled test. -/
theorem isometry_ae (a : ℝ) (ha : 0 < a) (f : TemporalNoise.Space H) :
    isometry a ha f =ᵐ[dt] fun t ↦ (Real.sqrt a)⁻¹ • f (a⁻¹*t) := by
  have h := ScaledMeasureL2.isometry_ae dt (MeasurableEquiv.mulLeft₀ a ha.ne')
    (ENNReal.ofReal a) (pushforward a ha) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr ha).ne' f
  rw [ENNReal.toReal_ofReal ha.le] at h
  exact h
end BCCK.TemporalNoiseDilation
