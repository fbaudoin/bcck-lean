module
public import BCCK.AhlforsMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Ahlfors growth excludes nonzero square-integrable constants -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace BCCK.AhlforsInfiniteMass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
  (o : X) (d c : ℝ) (hd : 0 < d) (hc : 0 < c)
  (h : ∀ R > 0, ENNReal.ofReal (c * R^d) ≤ μ (Metric.ball o R))

include hd hc h in
/-- Positive-dimensional lower volume growth at one center forces infinite total mass. -/
theorem measure_univ : μ Set.univ = ∞ := by
  have hlim := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_atTop hd).const_mul_atTop hc)
  apply top_unique
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (h R hR).trans (measure_mono (subset_univ _))

include hd hc h in
/-- The only original square-integrable constant profile is zero. -/
theorem memLp_const_iff_zero (a : ℝ) :
    MemLp (fun _ : X ↦ a) 2 μ ↔ a = 0 := by
  rw [memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞),
    measure_univ μ o d c hd hc h]
  simp

end BCCK.AhlforsInfiniteMass
