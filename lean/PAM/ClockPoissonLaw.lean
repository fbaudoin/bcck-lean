module

public import PAM.ClockCountRenewal
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Full Poisson marginals of the constructed common rate-one clock

The renewal equation identifies every exact-count probability, hence the
entire pushforward law of each count. No Poisson marginal is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical

noncomputable section

namespace PAM.ClockPoissonLaw

/-- Every count probability of the actual common clock has the rate-one Poisson value. -/
theorem mass_eq (n : ℕ) (t : ℝ≥0) :
    ClockCountRenewal.mass t n = Real.exp (-(t : ℝ)) * (t : ℝ) ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simpa using ClockCountRenewal.mass_zero t
  | succ n ih =>
    rw [ClockCountRenewal.mass_succ, ClockCountRenewal.integral_waiting_Ioc]
    calc
      _ = ∫ r in Ioc (0 : ℝ) (t : ℝ),
          (Real.exp (-(t : ℝ)) / n.factorial) * ((t : ℝ) - r) ^ n := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro r hr
        dsimp only
        have hrt : r.toNNReal ≤ t := by
          apply NNReal.coe_le_coe.mp
          simpa only [Real.coe_toNNReal _ hr.1.le] using hr.2
        rw [ih, NNReal.coe_sub hrt, Real.coe_toNNReal _ hr.1.le]
        have he : Real.exp (-r) * Real.exp (-((t : ℝ) - r)) = Real.exp (-(t : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [mul_div_assoc, ← mul_assoc, he]
        ring
      _ = ∫ r in (0 : ℝ)..(t : ℝ),
          (Real.exp (-(t : ℝ)) / n.factorial) * ((t : ℝ) - r) ^ n :=
        (intervalIntegral.integral_of_le t.property).symm
      _ = (Real.exp (-(t : ℝ)) / n.factorial) *
          ((t : ℝ) ^ (n + 1) / (n + 1)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ n) (t : ℝ)]
        simp
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [div_mul_eq_div_mul_one_div]
        ring

/-- The actual count at any time is measurable on the original common sample space. -/
theorem measurable_count (t : ℝ≥0) : Measurable (ExponentialClock.count t) :=
  ExponentialClock.measurable_count.comp (measurable_const.prodMk measurable_id)

/-- The entire marginal law of the existing count is Poisson with parameter t. -/
theorem count_hasLaw (t : ℝ≥0) :
    HasLaw (ExponentialClock.count t) (poissonMeasure t) ExponentialWaiting.law where
  aemeasurable := (measurable_count t).aemeasurable
  map_eq := by
    apply Measure.ext_of_singleton
    intro n
    rw [Measure.map_apply (measurable_count t) (measurableSet_singleton n)]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change ClockCountRenewal.mass t n = (poissonMeasure t).real {n}
    rw [mass_eq, poissonMeasure_real_singleton]

end PAM.ClockPoissonLaw
