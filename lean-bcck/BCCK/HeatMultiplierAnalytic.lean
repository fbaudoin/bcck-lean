module
public import BCCK.HeatMultiplierDerivative
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Operator-norm analyticity of the original heat multipliers at positive times -/

@[expose] public section
open Set Filter
open scoped Topology NNReal ENNReal Nat
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.HeatMultiplierAnalytic

open HeatResolventRangeCalculus Polynomial

private def coefficient (t : ℝ) (n : ℕ) : C(Coordinate, ℝ) where
  toFun q := (Real.exp t / (n ! : ℝ)) *
    (((1 - C t⁻¹ * X)^n : ℝ[X]).eval ((q.val / t)⁻¹) * expNegInvGlue (q.val / t))
  continuous_toFun := continuous_const.mul <|
    (expNegInvGlue.continuous_polynomial_eval_inv_mul ((1 - C t⁻¹ * X)^n)).comp
      (continuous_subtype_val.div_const t)

private theorem coefficient_zero (t : ℝ) (n : ℕ) (q : Coordinate) (hq : q.val = 0) :
    coefficient t n q = 0 := by
  simp [coefficient, hq, expNegInvGlue.zero]

private theorem coefficient_pos (t : ℝ) (ht : 0 < t) (n : ℕ) (q : Coordinate) (hq : 0 < q.val) :
    coefficient t n q = Real.exp (-t * (q.val⁻¹ - 1)) * ((-(q.val⁻¹ - 1))^n / n !) := by
  have hp := phi_apply_pos t ht q hq
  simp only [phi, dite_eq_left ht, ContinuousMap.curry_apply, positivePhi, ContinuousMap.coe_mk] at hp
  have hq' : (1 - t⁻¹ * (q.val / t)⁻¹) = -(q.val⁻¹ - 1) := by
    rw [inv_div]
    field_simp
    ring
  simp only [coefficient, ContinuousMap.coe_mk, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, hq']
  rw [← hp]
  ring

private def series (t : ℝ) : FormalMultilinearSeries ℝ ℝ C(Coordinate, ℝ) :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (coefficient t n)

private theorem coefficient_norm_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ‖coefficient t n‖ ≤ 1 / t^n := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro q
  by_cases hq : q.val = 0
  · rw [coefficient_zero t n q hq, norm_zero]
    positivity
  have hp : 0 < q.val := lt_of_le_of_ne q.property.1 (Ne.symm hq)
  let a := q.val⁻¹ - 1
  have ha : 0 ≤ a := sub_nonneg.mpr ((one_le_inv₀ hp).mpr q.property.2)
  rw [coefficient_pos t ht n q hp, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le, norm_div, norm_pow, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg ha, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  change Real.exp (-t * a) * (a^n / n !) ≤ 1 / t^n
  apply (le_div_iff₀ (pow_pos ht n)).mpr
  have hb := Real.pow_div_factorial_le_exp (t * a) (mul_nonneg ht.le ha) n
  calc
    _ = Real.exp (-(t * a)) * ((t * a)^n / n !) := by rw [mul_pow, neg_mul]; ring
    _ ≤ Real.exp (-(t * a)) * Real.exp (t * a) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem series_radius (t : ℝ) (ht : 0 < t) :
    (↑t.toNNReal : ℝ≥0∞) ≤ (series t).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  rw [series, ContinuousMultilinearMap.norm_mkPiRing]
  simpa only [Real.coe_toNNReal t ht.le] using
    (le_div_iff₀ (pow_pos ht n)).mp (coefficient_norm_le t ht n)

private theorem hasSum_coefficient_apply (t : ℝ) (ht : 0 < t) (h : ℝ) (hth : 0 < t + h)
    (q : Coordinate) : HasSum (fun n : ℕ ↦ h^n * coefficient t n q) (phi (t + h) q) := by
  by_cases hq : q.val = 0
  · simpa only [coefficient_zero t _ q hq, mul_zero, phi_apply_zero _ hth q hq] using
      (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
  have hp : 0 < q.val := lt_of_le_of_ne q.property.1 (Ne.symm hq)
  let a := q.val⁻¹ - 1
  have hSeries := (NormedSpace.expSeries_div_hasSum_exp (h * -a)).mul_left (Real.exp (-t * a))
  simp only [← Real.exp_eq_exp_ℝ] at hSeries
  have hsum : Real.exp (-t * a) * Real.exp (h * -a) = phi (t + h) q := by
    rw [← Real.exp_add, phi_apply_pos (t + h) hth q hp]
    congr 1
    dsimp [a]
    ring
  rw [← hsum]
  convert hSeries using 1
  funext n
  rw [coefficient_pos t ht n q hp, mul_pow]
  change h^n * (Real.exp (-t * a) * ((-a)^n / n !)) = _
  ring

/-- The genuine positive-time heat multiplier has a power series in supremum norm. -/
private theorem hasFPowerSeriesOnBall_phi (t : ℝ) (ht : 0 < t) :
    HasFPowerSeriesOnBall phi (series t) t (↑t.toNNReal : ℝ≥0∞) := by
  refine ⟨series_radius t ht, ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr ht), ?_⟩
  intro h hh
  have ht' : 0 < t + h := by
    have habs : |h| < t := by
      have hn : ‖h‖₊ < t.toNNReal := by
        simpa only [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, enorm_lt_coe] using hh
      rw [← Real.norm_eq_abs, ← Real.coe_toNNReal t ht.le]
      exact NNReal.coe_lt_coe.mpr hn
    linarith [(abs_lt.mp habs).1]
  have hs := (series t).summable (Metric.eball_subset_eball (series_radius t ht) hh)
  convert hs.hasSum using 1
  apply ContinuousMap.ext
  intro q
  have he := (ContinuousMap.evalCLM ℝ q).hasSum hs.hasSum
  have hq := hasSum_coefficient_apply t ht h ht' q
  have hq' : HasSum (fun n : ℕ ↦ (ContinuousMap.evalCLM ℝ q) (series t n fun _ ↦ h))
      (phi (t + h) q) := by
    convert hq using 1
    funext n
    simp [series, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const]
  exact hq'.unique he

/-- The multiplier is real analytic in supremum norm throughout positive times. -/
theorem analyticAt_phi (t : ℝ) (ht : 0 < t) : AnalyticAt ℝ phi t :=
  (hasFPowerSeriesOnBall_phi t ht).analyticAt

end BCCK.HeatMultiplierAnalytic
