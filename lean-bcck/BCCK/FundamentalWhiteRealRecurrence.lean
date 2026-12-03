module
public import BCCK.FundamentalWhiteMeasurableSupremum
public import BCCK.FundamentalRealLagIntegral

/-! # The literal real-integral recurrence for the white norm supremum -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalWhiteExactRecurrence

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (hc : ∀ x y, ContinuousOn (fun t : ℝ ↦ p t x y) (Ioi 0))

local notation "M" => energySup μ p β
local notation "L" => FundamentalWhiteEnergy.lateEnergy μ p β

include heat hr hr1 hC hU hc in
private theorem lag_integral (n : ℕ) (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun u ↦ u^(-r)*(M n (T-u)).toReal) (Ioc 0 (T/2)) ∧
      (∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (u^(-r))*M n (T-u)) =
        ENNReal.ofReal (∫ u in Ioc 0 (T/2), u^(-r)*(M n (T-u)).toReal) := by
  let B := C^2*(2*β^2*2^(2*r)*WhiteHeatChainEnergy.lagConstant r C 1)^n
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg (by positivity)
      (WhiteHeatChainEnergy.lagConstant_nonneg r C 1 hr1 hC zero_lt_one)) n)
  apply FundamentalRealLagIntegral.integrable_and_lintegral (-r) T
    (B*(T/2)^(-2*r)*Real.exp T) (by linarith) hT
    (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (half_pos hT).le _)) (Real.exp_pos _).le)
    (M n) (measurable_positive_energySup μ p β heat hc n)
  intro s hs
  have hs' : 0 < s := (half_pos hT).trans_le hs.1
  refine (energySup_le_damped μ p β heat r C hr hr1 hC hU 1 zero_lt_one n s hs').trans ?_
  simp only [one_mul]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hT) hs.1
      (by linarith)) hB)
    (Real.exp_le_exp.mpr hs.2) (Real.exp_pos _).le
    (mul_nonneg hB (Real.rpow_nonneg (half_pos hT).le _))

include heat hr hr1 hC hU hc in
/-- The source recurrence is an ordinary real interval integral of the actual white supremum. -/
theorem normSup_succ_real_le (n : ℕ) (T : ℝ) (hT : 0 < T) :
    (M (n+1) T).toReal ≤ (2*β^2*(C*2^(-r))) *
      ∫ u in 0..(T/2), u^(-r)*(M n (T-u)).toReal := by
  have h := energySup_succ_le μ p β heat r C hr hr1 hC hU n T
  have he := (lag_integral μ p β heat r C hr hr1 hC hU hc n T hT).2
  let c : ℝ := 2*β^2*(C*2^(-r))
  have hc' : 0 ≤ c := mul_nonneg (by positivity) (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
  have hi : 0 ≤ ∫ u in Ioc 0 (T/2), u^(-r)*(M n (T-u)).toReal := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro u hu
    exact mul_nonneg (Real.rpow_nonneg hu.1.le _) ENNReal.toReal_nonneg
  rw [he,← ENNReal.ofReal_mul hc'] at h
  rw [intervalIntegral.integral_of_le (half_pos hT).le]
  have ht := (ENNReal.toReal_le_toReal (energySup_lt_top μ p β heat r C hr hr1 hC hU _ T hT).ne
    ENNReal.ofReal_ne_top).mpr h
  simpa only [ENNReal.toReal_ofReal (mul_nonneg hc' hi)] using ht

end BCCK.FundamentalWhiteExactRecurrence
