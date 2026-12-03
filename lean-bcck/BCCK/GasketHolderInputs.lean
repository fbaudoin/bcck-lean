module
public import BCCK.GasketSharpWeakBakryEmery
public import BCCK.GasketEuclideanHeatBounds
public import BCCK.GasketSourceHeatData
public import BCCK.SourceWhiteHolder
public import BCCK.SourceColoredHolder

/-! # The original gasket data used by both PAM Hölder theorems -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHolderInputs
open GasketDilationSpace GasketNormalizedMeasure GasketIntrinsicMetric GasketDimensions

local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "q" => (1/(walk-1))
local notation "κ" => (walk-hausdorff)

theorem heat_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ t > 0, ∀ x y : Space,
        c*t^(-(hausdorff/walk))*Real.exp (-(C*(dist x y^walk/t)^q)) ≤ p t x y) ∧
      (∀ t > 0, ∀ x y : Space,
        p t x y ≤ C*t^(-(hausdorff/walk))*Real.exp (-(c*(dist x y^walk/t)^q))) := by
  obtain ⟨c,C,hc,hC,h⟩ := GasketEuclideanHeatBounds.subgaussian
  exact ⟨c,C,hc,hC,fun t ht x y ↦ (h t ht x y).1,fun t ht x y ↦ (h t ht x y).2⟩

theorem ahlfors :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (x : Space) (R : ℝ), 0 < R →
        ENNReal.ofReal (c*R^hausdorff) ≤ μ (Metric.ball x R)) ∧
      (∀ (x : Space) (R : ℝ), 0 < R →
        μ (Metric.ball x R) ≤ ENNReal.ofReal (C*R^hausdorff)) := by
  obtain ⟨c,C,hc,hC,h⟩ := GasketEuclideanHeatBounds.ahlfors
  exact ⟨c,C,hc,hC,fun x R hR ↦ (h x R hR).1,fun x R hR ↦ (h x R hR).2⟩

theorem kappa_range : 0 < κ ∧ κ ≤ 1 := by
  constructor
  · exact sub_pos.mpr hausdorff_lt_walk
  · rw [← GasketHeatEvaluation.exponent_eq]
    change Real.log (5/3) / Real.log 2 ≤ 1
    apply (div_le_one (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    exact Real.log_le_log (by norm_num) (by norm_num)

theorem weakBakryEmery :
    ∃ C : ℝ, 0 < C ∧ HeatSpatialSmoothing.WeakBakryEmery μ p κ walk C := by
  exact GasketSharpWeakBakryEmery.weakBakryEmery

theorem time_exponent_pos : 0 < q := by
  have h : (1:ℝ) < walk := (by norm_num : (1:ℝ)<2).trans_le two_le_walk
  exact one_div_pos.mpr (sub_pos.mpr h)

end BCCK.GasketHolderInputs
