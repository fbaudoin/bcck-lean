module
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import BCCK.WhiteNoiseSpace
/-! # The separate white source ball-test indicator

The potential is the literal raw indicator. Its actual original L² vector has
squared norm equal to ball mass; no order-zero Riesz kernel is used.
-/

@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace BCCK.WhiteBallTest
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (dh C : ℝ) (hC : 0 < C)
  (hu : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))

/-- The actual white spatial vector of the literal ball indicator. -/
def indicator (x : X) (r : ℝ) (hr : 0 < r) : WhiteNoiseSpace.Spatial μ :=
  indicatorConstLp 2 measurableSet_ball
    ((hu x r hr).trans_lt ENNReal.ofReal_lt_top).ne (1:ℝ)

/-- The white spatial vector represents the literal indicator on the original measure. -/
theorem coe_ae (x : X) (r : ℝ) (hr : 0 < r) :
    (indicator μ dh C hu x r hr : X → ℝ) =ᵐ[μ]
      (ball x r).indicator (fun _ ↦ (1:ℝ)) := indicatorConstLp_coeFn

/-- White covariance norm is exactly the original ball mass. -/
theorem norm_sq (x : X) (r : ℝ) (hr : 0 < r) :
    ‖indicator μ dh C hu x r hr‖^2 = (μ (ball x r)).toReal := by
  rw [indicator,norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp only [norm_one,one_mul,ENNReal.toReal_ofNat,Measure.real]
  rw [← Real.rpow_natCast,← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

include hC in
/-- The white branch keeps the potential equal to the literal indicator everywhere. -/
theorem estimates (x : X) (r : ℝ) (hr : 0 < r) :
    (∀ z ∈ ball x r, (1:ℝ) ≤ (ball x r).indicator (fun _ ↦ (1:ℝ)) z) ∧
    (∀ z, (ball x r).indicator (fun _ ↦ (1:ℝ)) z ≤ 1) ∧
    ‖indicator μ dh C hu x r hr‖^2 ≤ C*r^dh := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    simp [hz]
  · intro z
    by_cases hz : z ∈ ball x r <;> simp [hz]
  · rw [norm_sq μ dh C hu x r hr]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu x r hr)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)))
end BCCK.WhiteBallTest
