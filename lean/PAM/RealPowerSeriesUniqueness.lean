module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Coefficient uniqueness for actual everywhere convergent real power series

Absolute convergence is obtained from real unconditional summability. The
analytic uniqueness theorem is applied only after its convergence radius and
actual series representation have both been discharged.
-/

@[expose] public section

open scoped Topology NNReal ENNReal

noncomputable section

namespace PAM.RealPowerSeriesUniqueness

/-- An actual everywhere convergent scalar power series has unique coefficients. -/
theorem coefficients_eq (a b : ℕ → ℝ) (f : ℝ → ℝ)
    (ha : ∀ r : ℝ, HasSum (fun n ↦ r ^ n * a n) (f r))
    (hb : ∀ r : ℝ, HasSum (fun n ↦ r ^ n * b n) (f r)) : a = b := by
  have make (c : ℕ → ℝ) (hc : ∀ r : ℝ, HasSum (fun n ↦ r ^ n * c n) (f r)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    have hr : (FormalMultilinearSeries.ofScalars ℝ c).radius = ⊤ := by
      apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
      intro r
      simpa only [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_of_nonneg r.coe_nonneg, mul_comm] using
          (hc r).summable.abs
    apply HasFPowerSeriesOnBall.hasFPowerSeriesAt (r := ⊤)
    refine ⟨le_of_eq hr.symm, by simp, ?_⟩
    intro r _
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm]
      using hc r
  have he := (make a ha).eq_formalMultilinearSeries (make b hb)
  funext n
  have hn := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n (fun _ ↦ 1)) he
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using hn

end PAM.RealPowerSeriesUniqueness
