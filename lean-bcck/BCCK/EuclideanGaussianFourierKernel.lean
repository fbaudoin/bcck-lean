module
public import BCCK.EuclideanGaussianMoment
public import BCCK.EuclideanGaussianHeatBounds
public import Mathlib.Analysis.Fourier.FourierTransform

/-! # Exact Fourier transform of the genuine Euclidean Gaussian heat row -/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped FourierTransform RealInnerProductSpace
noncomputable section

namespace BCCK.EuclideanGaussianHeat

/-- The exact frequency multiplier in the (2π) Fourier convention. -/
def heatMultiplier {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  (Real.exp (-4 * Real.pi^2 * t * ‖ξ‖^2) : ℝ)

/-- The Gaussian heat row centered at the origin transforms to the heat multiplier. -/
theorem fourier_origin {n : ℕ} (t : ℝ) (ht : 0 < t) (ξ : Space n) :
    𝓕 (fun y : Space n ↦ (kernel t 0 y : ℂ)) ξ = heatMultiplier t ξ := by
  let a := Real.sqrt (2*t)
  let w : Space n := (-2 * Real.pi * a) • ξ
  have hs : a^2 = 2*t := Real.sq_sqrt (by positivity)
  have hslice : Continuous (fun y : Space n ↦ kernel t 0 y) := by
    have hc := (continuousOn_kernel n).comp_continuous
      (show Continuous (fun y : Space n ↦ (t, (0, y))) by fun_prop)
      (fun _ ↦ ht)
    exact hc
  have hd : Measurable (fun y : Space n ↦ ENNReal.ofReal (kernel t 0 y)) :=
    hslice.measurable.ennreal_ofReal
  have hcalc : charFun (transition t (0:Space n)) ((-2*Real.pi) • ξ) =
      𝓕 (fun y : Space n ↦ (kernel t 0 y : ℂ)) ξ := by
    rw [charFun_apply, transition,
      integral_withDensity_eq_integral_toReal_smul hd (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards [] with y
    rw [ENNReal.toReal_ofReal (positive t ht 0 y).le, real_inner_smul_right, Algebra.smul_def,
      smul_eq_mul, mul_comm]
    rfl
  have hm : charFun (transition t (0:Space n)) ((-2*Real.pi) • ξ) =
      charFun (stdGaussian (Space n)) w := by
    rw [transition_eq_stdGaussian_map t ht, charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [w, a]
    simp only [zero_add, real_inner_smul_left, real_inner_smul_right]
    rw [mul_assoc (-2*Real.pi) (Real.sqrt (2*t)) (inner ℝ y ξ)]
  rw [← hcalc, hm, charFun_stdGaussian, heatMultiplier, ofReal_exp]
  congr 1
  have hw : ‖w‖ ^ 2 = 8 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [mul_pow, hs]
    ring
  have hreal : -‖w‖ ^ 2 / 2 = -4 * Real.pi^2 * t * ‖ξ‖^2 := by
    rw [hw]
    ring
  have hc := congrArg Complex.ofReal hreal
  push_cast at hc ⊢
  exact hc

end BCCK.EuclideanGaussianHeat
