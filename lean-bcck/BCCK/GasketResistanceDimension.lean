module

public import BCCK.GasketResistanceMetric
public import BCCK.ResistanceDimensionTransfer
public import BCCK.GasketDimensions

/-! # The exact Hausdorff dimension in the original gasket resistance metric -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.GasketResistanceDimension

open GasketDilationSpace GasketLocalResistance GasketDimensions

local notation "I" => GasketIntrinsicMetric.metric
local notation "R" => GasketResistanceMetric.metric
local notation "M" => GasketScaleCutoff.cutoffConstant
local notation "d" => GasketIntrinsicMetric.distance

/-- The genuine metric of the original variational resistance has the exact
dimension of the paper's nested-fractal comparison for the infinite gasket. -/
theorem dimension_eq (o : Space) :
    @dimH Space (R).toEMetricSpace univ = ENNReal.ofReal (hausdorff / (walk - hausdorff)) := by
  let h : ℝ≥0 := ⟨hausdorff, positive_hausdorff.le⟩
  let θ : ℝ≥0 := ⟨resistanceExponent, resistanceExponent_pos.le⟩
  let c : ℝ≥0 := ⟨M⁻¹, inv_nonneg.mpr GasketScaleCutoff.cutoffConstant_pos.le⟩
  let C : ℝ≥0 := ⟨resistanceConstant^2, sq_nonneg _⟩
  have hh : 0 < h := positive_hausdorff
  have hθ : 0 < θ := resistanceExponent_pos
  have hc : 0 < c := inv_pos.mpr GasketScaleCutoff.cutoffConstant_pos
  obtain ⟨a, b, ha, hb, hball⟩ := GasketBallVolume.ahlfors
  have hd := @ResistanceDimensionTransfer.dimH_univ_eq_Ahlfors Space Space I R
    (Equiv.refl Space) θ c C hθ hc
    GasketEffectiveResistance.le_resistance GasketEffectiveResistance.resistance_le
    (inferInstance : MeasurableSpace Space) GasketIntrinsicBorel.compatible
    GasketNormalizedMeasure.normalized h hh a b ha hb
    (fun x t ht ↦ (hball x t ht).1)
    (fun x t ht ↦ (hball x t ht).2) o
  have he : resistanceExponent = walk - hausdorff :=
    resistanceExponent_eq_dimension_difference
  rw [hd, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_div]
  exact congrArg ENNReal.ofReal (congrArg (hausdorff / ·) he)

end BCCK.GasketResistanceDimension
