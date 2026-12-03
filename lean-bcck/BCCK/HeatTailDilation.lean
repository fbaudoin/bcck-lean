module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Actual one-time heat tails by dilation of the source sub-Gaussian bounds

An exact positive time dilation compares a heat row with a dilated heat row,
retaining the source constants. Unit row mass then bounds the original spatial
tail. This is a one-time displacement estimate; no stopping-time exit or path
supremum is asserted.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

namespace BCCK.HeatTailDilation

/-- The exact source time dilation; q will be 1/(dw-1). -/
def dilation (q c C : ℝ) : ℝ := (2 * C / c) ^ (1 / q)

/-- The exact fixed comparison prefactor, before endpoints/time are chosen. -/
def prefactor (r q c C : ℝ) : ℝ := (C / c) * dilation q c C ^ r

/-- Positive source coefficients make the literal dilation positive. -/
theorem dilation_pos {q c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    0 < dilation q c C :=
  Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hC) hc) _

/-- The defining dilation has exactly the required q-th power, not an asymptotic substitute. -/
theorem dilation_pow {q c C : ℝ} (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) :
    dilation q c C ^ q = 2 * C / c := by
  unfold dilation
  rw [one_div, Real.rpow_inv_rpow (div_pos (mul_pos two_pos hC) hc).le hq.ne']

/-- The fixed prefactor is positive for every real heat dimension ratio r. -/
theorem prefactor_pos (r : ℝ) {q c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    0 < prefactor r q c C :=
  mul_pos (div_pos hC hc) (Real.rpow_pos_of_pos (dilation_pos hc hC) _)

/-- The exact exponential rescaling caused by the actual source dilation. -/
theorem dilation_exponent (dw q c C D t : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 ≤ D) (ht : 0 < t) :
    C * (D ^ dw / (dilation q c C * t)) ^ q =
      (c / 2) * (D ^ dw / t) ^ q := by
  have hθ := dilation_pos (q := q) hc hC
  have hr : D ^ dw / (dilation q c C * t) = (D ^ dw / t) / dilation q c C := by
    field_simp
  rw [hr, Real.div_rpow (div_nonneg (Real.rpow_nonneg hD _) ht.le) hθ.le,
    dilation_pow hq hc hC]
  field_simp

/-- Both original power and exponential normalizations match exactly after dilation. -/
theorem profile_identity (r dw q c C D t : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
    (hD : 0 ≤ D) (ht : 0 < t) :
    prefactor r q c C * Real.exp (-((c / 2) * (D ^ dw / t) ^ q)) *
        (c * (dilation q c C * t) ^ (-r) *
          Real.exp (-(C * (D ^ dw / (dilation q c C * t)) ^ q))) =
      C * t ^ (-r) * Real.exp (-(c * (D ^ dw / t) ^ q)) := by
  have hθ := dilation_pos (q := q) hc hC
  have hpow : prefactor r q c C * (c * (dilation q c C * t) ^ (-r)) = C * t ^ (-r) := by
    rw [prefactor, Real.mul_rpow hθ.le ht.le, Real.rpow_neg hθ.le]
    field_simp
  calc
    _ = (prefactor r q c C * (c * (dilation q c C * t) ^ (-r))) *
        (Real.exp (-((c / 2) * (D ^ dw / t) ^ q)) *
          Real.exp (-(C * (D ^ dw / (dilation q c C * t)) ^ q))) := by ring
    _ = _ := by
      rw [hpow, dilation_exponent dw q c C D t hq hc hC hD ht, ← Real.exp_add]
      congr 2
      ring

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y,
    c * t ^ (-r) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y,
    p t x y ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

include hc hlower
/-- Actual lower heat estimates supply nonnegative positive-time row values. -/
theorem heat_nonneg (t : ℝ) (ht : 0 < t) (x y : X) : 0 ≤ p t x y :=
  (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le).trans
    (hlower t ht x y)

include hdw hc hC hlower hupper
/-- The exact source two-sided bounds give the dilated heat comparison at every endpoint. -/
theorem comparison (t : ℝ) (ht : 0 < t) (x y : X) :
    p t x y ≤ prefactor r (1 / (dw - 1)) c C *
      Real.exp (-((c / 2) * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) *
        p (dilation (1 / (dw - 1)) c C * t) x y := by
  have hq : 0 < 1 / (dw - 1) := one_div_pos.mpr (sub_pos.mpr hdw)
  have hθ := dilation_pos (q := 1 / (dw - 1)) hc hC
  have hl := hlower (dilation (1 / (dw - 1)) c C * t) (mul_pos hθ ht) x y
  have hm := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (prefactor_pos r (q := 1 / (dw - 1)) hc hC).le
      (Real.exp_pos (-((c / 2) * (dist x y ^ dw / t) ^ (1 / (dw - 1))))).le)
  rw [profile_identity r dw (1 / (dw - 1)) c C (dist x y) t hq hc hC dist_nonneg ht] at hm
  exact (hupper t ht x y).trans hm

/-- Outside a fixed radius the exact comparison exponent can be frozen uniformly in y. -/
theorem comparison_outside (R t : ℝ) (hR : 0 < R) (ht : 0 < t) (x y : X)
    (hxy : R ≤ dist x y) :
    p t x y ≤ prefactor r (1 / (dw - 1)) c C *
      Real.exp (-((c / 2) * (R ^ dw / t) ^ (1 / (dw - 1)))) *
        p (dilation (1 / (dw - 1)) c C * t) x y := by
  have hq : 0 < 1 / (dw - 1) := one_div_pos.mpr (sub_pos.mpr hdw)
  have hz : (R ^ dw / t) ^ (1 / (dw - 1)) ≤
      (dist x y ^ dw / t) ^ (1 / (dw - 1)) :=
    Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hR.le _) ht.le)
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hR.le hxy (by linarith)) ht.le) hq.le
  have he : Real.exp (-((c / 2) * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤
      Real.exp (-((c / 2) * (R ^ dw / t) ^ (1 / (dw - 1)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hz (half_pos hc).le))
  have hpn := heat_nonneg p r dw c C hc hlower
    (dilation (1 / (dw - 1)) c C * t) (mul_pos (dilation_pos hc hC) ht) x y
  exact (comparison p r dw c C hdw hc hC hlower hupper t ht x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (prefactor_pos r hc hC).le) hpn)

/-- The actual spatial mass outside an open metric ball, at one fixed time. -/
def tail [MeasurableSpace X] (μ : Measure X) (t : ℝ) (x : X) (R : ℝ) : ℝ :=
  ∫ y in (Metric.ball x R)ᶜ, p t x y ∂μ

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

include hmass
omit hdw hc hC hlower hupper [MetricSpace X] [OpensMeasurableSpace X] in
/-- Unit Bochner row mass forces actual row integrability. -/
theorem row_integrable (t : ℝ) (ht : 0 < t) (x : X) : Integrable (p t x) μ := by
  by_contra h
  have hh := hmass t ht x
  rw [integral_undef h] at hh
  exact zero_ne_one hh

include hdw hc hC hlower hupper hmass
/-- Genuine unit row mass yields the exact one-time displacement bound. -/
theorem tail_le (R t : ℝ) (hR : 0 < R) (ht : 0 < t) (x : X) :
    tail p μ t x R ≤ prefactor r (1 / (dw - 1)) c C *
      Real.exp (-((c / 2) * (R ^ dw / t) ^ (1 / (dw - 1)))) := by
  let M := prefactor r (1 / (dw - 1)) c C *
    Real.exp (-((c / 2) * (R ^ dw / t) ^ (1 / (dw - 1))))
  let θ := dilation (1 / (dw - 1)) c C
  have hθt : 0 < θ * t := mul_pos (dilation_pos hc hC) ht
  have hi := row_integrable p μ hmass t ht x
  have hj := row_integrable p μ hmass (θ * t) hθt x
  have hM : 0 ≤ M := mul_nonneg (prefactor_pos r hc hC).le (Real.exp_pos _).le
  have hn : ∀ y, 0 ≤ p (θ * t) x y := heat_nonneg p r dw c C hc hlower _ hθt x
  have hb : ∫ y in (Metric.ball x R)ᶜ, p (θ * t) x y ∂μ ≤ 1 := by
    calc
      _ ≤ ∫ y, p (θ * t) x y ∂μ := setIntegral_le_integral hj (ae_of_all μ hn)
      _ = 1 := hmass _ hθt x
  calc
    tail p μ t x R ≤ ∫ y in (Metric.ball x R)ᶜ, M * p (θ * t) x y ∂μ := by
      apply integral_mono_ae hi.integrableOn (hj.const_mul M).integrableOn
      filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with y hy
      have hxy : R ≤ dist x y := by
        have hh : ¬ dist y x < R := hy
        simpa [dist_comm] using le_of_not_gt hh
      exact comparison_outside p r dw c C hdw hc hC hlower hupper R t hR ht x y hxy
    _ = M * ∫ y in (Metric.ball x R)ᶜ, p (θ * t) x y ∂μ := integral_const_mul _ _
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hb hM
    _ = _ := mul_one M

omit hdw hc hC hlower hupper hmass [OpensMeasurableSpace X] in
/-- The exact fixed-radius exponential envelope vanishes as positive time tends to zero. -/
theorem envelope_tendsto_zero (A c R dw : ℝ) (hc : 0 < c) (hR : 0 < R)
    (hdw : 1 < dw) :
    Tendsto (fun t : ℝ => A * Real.exp (-((c / 2) *
      (R ^ dw / t) ^ (1 / (dw - 1))))) (𝓝[>] 0) (𝓝 0) := by
  let q := 1 / (dw - 1)
  have hq : 0 < q := one_div_pos.mpr (sub_pos.mpr hdw)
  have hb : 0 < (c / 2) * (R ^ dw) ^ q :=
    mul_pos (half_pos hc) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hR _) _)
  have hh := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq)).const_mul_atTop hb
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hh
  have hfinal := he.const_mul A
  simp only [mul_zero] at hfinal
  apply hfinal.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  change A * Real.exp (-((c / 2) * (R ^ dw) ^ q * t ^ (-q))) =
    A * Real.exp (-((c / 2) * (R ^ dw / t) ^ q))
  rw [Real.div_rpow (Real.rpow_nonneg hR.le _) ht.le, Real.rpow_neg ht.le]
  apply congrArg (fun z : ℝ => A * Real.exp (-z))
  ring

include hdw hc hC hlower hupper hmass
/-- Actual one-time heat mass outside every positive radius tends to zero at positive time zero. -/
theorem tail_tendsto_zero (R : ℝ) (hR : 0 < R) (x : X) :
    Tendsto (fun t => tail p μ t x R) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero'
    (eventually_of_mem self_mem_nhdsWithin fun t ht =>
      integral_nonneg fun y => heat_nonneg p r dw c C hc hlower t ht x y)
    (eventually_of_mem self_mem_nhdsWithin fun t ht =>
      tail_le p r dw c C hdw hc hC hlower hupper μ hmass R t hR ht x)
  exact envelope_tendsto_zero _ c R dw hc hR hdw

end BCCK.HeatTailDilation
