module

public import BCCK.CaloricCylinderPower

/-! # Nested early cylinders with exact spatial-mass scale factors -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.HarnackGrowingWindows

def rate (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem rate_pos (n : ℕ) : 0 < rate n := pow_pos (by norm_num) _

theorem rate_le_one (n : ℕ) : rate n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem rate_succ (n : ℕ) : rate (n+1) = rate n/2 := by rw [rate,rate,pow_succ]; ring

def radius (R : ℝ) (n : ℕ) : ℝ := (2-rate n)*R

def times (dw R a b : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (a-(1-rate n)*R^dw) (b+(1-rate n)*R^dw)

theorem radius_zero (R : ℝ) : radius R 0 = R := by simp [radius,rate]; ring

theorem times_zero (dw R a b : ℝ) : times dw R a b 0 = Ioo a b := by simp [times,rate]

theorem radius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < radius R n :=
  mul_pos (by linarith [rate_le_one n]) hR

theorem radius_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : radius R n ≤ 2*R := by
  unfold radius
  exact mul_le_mul_of_nonneg_right (by linarith [rate_pos n]) hR

theorem time_next (dw R a b : ℝ) (hR : 0 < R) (n : ℕ) :
    times dw R a b n ⊆ times dw R a b (n+1) := by
  have hh : 0 ≤ rate n*R^dw := mul_nonneg (rate_pos n).le (Real.rpow_nonneg hR.le _)
  apply Ioo_subset_Ioo <;> rw [rate_succ] <;> linarith

theorem time_outer (dw R a b : ℝ) (hR : 0 < R) (n : ℕ) :
    times dw R a b n ⊆ Ioo (a-R^dw) (b+R^dw) := by
  have hh : 0 ≤ rate n*R^dw := mul_nonneg (rate_pos n).le (Real.rpow_nonneg hR.le _)
  apply Ioo_subset_Ioo <;> linarith

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)

/-- Each point of a growing window has a wider backward cylinder within
the next window. The smaller cylinder contains the given time and the
same spatial center. Its exact lower mass is geometric in the index. -/
theorem centers (dw dh c C R a b ζ : ℝ) (hdw : 1 ≤ dw) (hR : 0 < R)
    (hc : 0 < c) (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (hlo : ∀ x : X, ∀ r > 0, ENNReal.ofReal (c*r^dh) ≤ μ (Metric.ball x r))
    (hhi : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (C*r^dh))
    (z : X) (n : ℕ) (q : ℝ) (hq : q ∈ times dw R a b n) (x : X)
    (hx : x ∈ Metric.ball z (radius R n)) :
    ∃ (t r : ℝ), 0 < r ∧ q ∈ Ioo (t-(ζ*r)^dw) t ∧
      Ioo (t-r^dw) t ⊆ times dw R a b (n+1) ∧
      Metric.ball x r ⊆ Metric.ball z (radius R (n+1)) ∧
      μ (Metric.ball x (ζ*r)) < ∞ ∧
      c*(ζ/4)^dh*R^dh ≤ ((2:ℝ)^dh)^n*(μ (Metric.ball x (ζ*r))).toReal := by
  let fraction := rate n/4
  let r := fraction*R
  let t := q+(ζ*r)^dw/2
  have hfraction : 0 < fraction := div_pos (rate_pos n) (by norm_num)
  have hfraction₁ : fraction ≤ 1 := by dsimp [fraction]; linarith [rate_le_one n]
  have hr : 0 < r := mul_pos hfraction hR
  have hzR : 0 < ζ*r := mul_pos hζ hr
  have hdw₀ : 0 ≤ dw := zero_le_one.trans hdw
  have hpowr : r^dw ≤ fraction*R^dw := by
    rw [Real.mul_rpow hfraction.le hR.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hfraction.le hfraction₁ hdw)
      (Real.rpow_nonneg hR.le _)
  have hsmall : (ζ*r)^dw ≤ r^dw :=
    Real.rpow_le_rpow hzR.le (mul_le_of_le_one_left hr.le hζ₁) hdw₀
  have hp : 0 < (ζ*r)^dw := Real.rpow_pos_of_pos hzR _
  have hf : μ (Metric.ball x (ζ*r)) < ∞ := (hhi x _ hzR).trans_lt ENNReal.ofReal_lt_top
  refine ⟨t,r,hr,⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩,?_,?_,hf,?_⟩
  · have hMargin : fraction*R^dw ≤ (rate n/2)*R^dw := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR.le _)
      dsimp [fraction]
      linarith [rate_pos n]
    have hL := hq.1
    have hU := hq.2
    change a-(1-rate n)*R^dw < q at hL
    change q < b+(1-rate n)*R^dw at hU
    apply Ioo_subset_Ioo
    · rw [rate_succ]
      dsimp [t]
      linarith
    · rw [rate_succ]
      dsimp [t]
      linarith
  · intro y hy
    have hT := dist_triangle y x z
    change dist y x < r at hy
    change dist x z < radius R n at hx
    change dist y z < radius R (n+1)
    have hdiff : radius R (n+1) - radius R n = (rate n/2)*R := by
      rw [radius,radius,rate_succ]
      ring
    have hr' : r ≤ (rate n/2)*R := by dsimp [r,fraction]; nlinarith [mul_pos (rate_pos n) hR]
    linarith
  · have hvol := ENNReal.toReal_mono hf.ne (hlo x _ hzR)
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hzR.le _))] at hvol
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hvol (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _))
    have hgeom : ζ*r = ((ζ/4)*R)*rate n := by dsimp [r,fraction]; ring
    rw [hgeom,Real.mul_rpow (by positivity) (rate_pos n).le,
      Real.mul_rpow (by positivity : 0 ≤ ζ/4) hR.le]
    have h2 : ((2:ℝ)^dh)^n * (rate n)^dh = 1 := by
      have hh : ((2:ℝ)^n)*rate n = 1 := by rw [rate,← mul_pow]; norm_num
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
        mul_comm dh,Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast,
        ← Real.mul_rpow (by positivity) (rate_pos n).le,hh,Real.one_rpow]
    have he : c*(ζ/4)^dh*R^dh = ((2:ℝ)^dh)^n * (c * (((ζ/4)^dh*R^dh)*(rate n)^dh)) := by
      calc
        _ = c*(ζ/4)^dh*R^dh*1 := by rw [mul_one]
        _ = _ := by rw [← h2]; ring
    exact he.le

end BCCK.HarnackGrowingWindows
