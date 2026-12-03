module
public import BCCK.TemporalExtension
public import BCCK.PositiveTimeL2Equivalence

/-! Exact restriction of the original measure to the elapsed-time tail. -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartLagMeasure

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
local notation "dR" => TemporalNoise.timeMeasure

/-- Subtraction on nonnegative times preserves the actual positive-time measure
when measured only on the absolute tail strictly after the start. -/
theorem preserving_lag (a : ℝ≥0) : MeasurePreserving (fun t : ℝ≥0 ↦ t - a)
    ((ν).restrict (Ioi a)) ν := by
  have hc : MeasurePreserving NNReal.toReal ((ν).restrict (Ioi a))
      ((dR).restrict (Ioi (a : ℝ))) := by
    refine ⟨NNReal.continuous_coe.measurable,?_⟩
    have hp : NNReal.toReal ⁻¹' Ioi (a:ℝ) = Ioi a := rfl
    rw [← hp,← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioi,
      PositiveTimeL2Equivalence.measurePreserving_coe.map_eq]
  have h := PositiveTimeL2Equivalence.measurePreserving_toNNReal.comp
    ((TemporalExtension.lag_preserving_original (a:ℝ) a.property).comp hc)
  have hf : (Real.toNNReal ∘ (fun t : ℝ ↦ t - a) ∘ NNReal.toReal) =
      (fun t : ℝ≥0 ↦ t-a) := by
    funext t
    change ((t:ℝ)-a).toNNReal = t-a
    by_cases ht : a ≤ t
    · rw [← NNReal.coe_sub ht,Real.toNNReal_coe]
    · have hw : t ≤ a := le_of_lt (lt_of_not_ge ht)
      rw [tsub_eq_zero_of_le hw,
        Real.toNNReal_eq_zero.mpr (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hw))]
  exact hf ▸ h

end BCCK.RestartLagMeasure
