module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Quantitative exponential Jensen gap under genuine integrability

The global scalar remainder estimate and its expectation bound require no
Gaussian law, graph, or pointwise covariance. Constants are intentionally
nonoptimal; the quadratic remainder is the required feature.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace PAM.ExponentialJensenGap

/-- A global second-order exponential remainder bound. -/
theorem exp_le_one_add_self_add_sq_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hm : x ^ 2 ≤ x ^ 2 * Real.exp |x| := by nlinarith [sq_nonneg x]
  by_cases hx : |x| ≤ 1
  · have h := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    have hl := (le_abs_self (Real.exp x - 1 - x)).trans h
    linarith
  · have hs : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    by_cases hp : 0 ≤ x
    · have ha : |x| = x := abs_of_nonneg hp
      have hmul : Real.exp x ≤ x ^ 2 * Real.exp |x| := by
        rw [ha]
        nlinarith [Real.exp_pos x]
      linarith
    · have hn : x ≤ -1 := by rw [abs_of_neg (lt_of_not_ge hp)] at hx; linarith
      have hex : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hlin : -x ≤ x ^ 2 := by nlinarith
      linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An actual logarithmic Jensen gap is bounded by the integrated quadratic remainder. -/
theorem log_integral_exp_sub_integral_le (R : Ω → ℝ) (hR : Integrable R μ)
    (he : Integrable (fun ω ↦ Real.exp (R ω)) μ)
    (hB : Integrable (fun ω ↦ R ω ^ 2 * Real.exp |R ω|) μ) :
    Real.log (∫ ω, Real.exp (R ω) ∂μ) - (∫ ω, R ω ∂μ) ≤
      ∫ ω, R ω ^ 2 * Real.exp |R ω| ∂μ := by
  have hi := integral_mono he (((integrable_const (1 : ℝ)).add hR).add hB)
    (fun ω ↦ exp_le_one_add_self_add_sq_exp_abs (R ω))
  simp only [Pi.add_apply] at hi
  have hOne : Integrable (fun ω ↦ 1 + R ω) μ := (integrable_const (1 : ℝ)).add hR
  rw [integral_add hOne hB,
    integral_add (integrable_const (1 : ℝ)) hR, integral_const] at hi
  simp only [probReal_univ, one_smul] at hi
  have hl := Real.log_le_sub_one_of_pos (integral_exp_pos he)
  linarith

/-- The other side is genuine Jensen, under the same actual integrability hypotheses. -/
theorem integral_le_log_integral_exp (R : Ω → ℝ) (hR : Integrable R μ)
    (he : Integrable (fun ω ↦ Real.exp (R ω)) μ) :
    (∫ ω, R ω ∂μ) ≤ Real.log (∫ ω, Real.exp (R ω) ∂μ) := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ ↦ Set.mem_univ _)) hR he
  have hl := Real.log_le_log (Real.exp_pos _) hj
  simpa only [Real.log_exp] using hl

end PAM.ExponentialJensenGap
