module
public import PAM.GaussianAffineLaw

/-! # One-step Gaussian absolute moment increment bounds -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Interval
noncomputable section
namespace BCCK.GaussianIncrement

open PAM.GaussianAffineMoment

/-- The coefficient is uniform in the previous value and the variance. -/
def constant (p : ℝ) : ℝ := (p/2) * (2 : ℝ) ^ (p/2-1) *
  ((p-1) + (p-1)^(p/2))

theorem constant_pos (p : ℝ) (hp : 2 ≤ p) : 0 < constant p := by
  unfold constant
  have : 0 < p-1 := by linarith
  positivity

theorem rpow_add_le (q a b : ℝ) (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^q ≤ a^q + q * (2 : ℝ)^(q-1) * (a^(q-1)*b + b^q) := by
  let c := q * (a+b)^(q-1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF (x : ℝ) (hx : x ∈ [[a,a+b]]) : HasDerivAt (fun y : ℝ ↦ y^q) (q*x^(q-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hq)
  have hbound (x : ℝ) (hx : x ∈ [[a,a+b]]) : ‖deriv (fun y : ℝ ↦ y^q) x‖ ≤ c := by
    have hx' := hx
    rw [uIcc_of_le (le_add_of_nonneg_right hb)] at hx'
    rw [(hF x hx).deriv, Real.norm_of_nonneg
      (mul_nonneg (by linarith : 0 ≤ q) (Real.rpow_nonneg (ha.trans hx'.1) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha.trans hx'.1) hx'.2 (by linarith))
      (by linarith)
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx ↦ (hF x hx).differentiableAt) hbound (convex_uIcc a (a+b))
    (left_mem_uIcc : a ∈ [[a,a+b]]) (right_mem_uIcc : a+b ∈ [[a,a+b]])
  have hh : (a+b)^(q-1) ≤ (2 : ℝ)^(q-1) * (a^(q-1) + b^(q-1)) := by
    let m := max a b
    have hm : 0 ≤ m := ha.trans (le_max_left _ _)
    have hs : a+b ≤ 2*m := by linarith [le_max_left a b, le_max_right a b]
    calc
      _ ≤ (2*m)^(q-1) := Real.rpow_le_rpow (add_nonneg ha hb) hs (by linarith)
      _ = (2 : ℝ)^(q-1) * m^(q-1) := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total a b with hab | hba
        · rw [show m = b from max_eq_right hab]
          exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
        · rw [show m = a from max_eq_left hba]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  have hdiff : (a+b)^q-a^q ≤ c*b := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hb] using hd
  have hlast : b^(q-1)*b = b^q := by
    rw [← Real.rpow_add_one' hb (by linarith : q-1+1 ≠ 0), show q-1+1=q by ring]
  have he : c*b ≤ q * (2 : ℝ)^(q-1) * (a^(q-1)*b + b^q) := by
    calc
      _ ≤ q * ((2 : ℝ)^(q-1) * (a^(q-1) + b^(q-1))) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by linarith)) hb
      _ = _ := by rw [← hlast]; ring
  linarith [hdiff.trans he]

/-- The increment bound uses only the actual variance of the centered real Gaussian. -/
theorem integral_le (p : ℝ) (hp : 2 ≤ p) (a : ℝ) (v : ℝ≥0) :
    (∫ z : ℝ, |a+z|^p ∂gaussianReal 0 v) ≤ |a|^p +
      constant p * (|a|^(p-2) * v + (v : ℝ)^(p/2)) := by
  have hLaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨by fun_prop, by simp⟩
  have hle := PAM.GaussianAffineLaw.integral_abs_rpow_le hLaw p hp a 1
  simp only [id_eq, one_mul, one_pow, mul_one] at hle
  have hquad : a^2 = |a|^(2 : ℝ) := by rw [Real.rpow_two, sq_abs]
  have ha (q : ℝ) : (a^2)^q = |a|^(2*q) := by
    rw [hquad, Real.rpow_mul (abs_nonneg _)]
  have hp1 : 0 ≤ p-1 := by linarith
  have hb : 0 ≤ (p-1)*(v : ℝ) := mul_nonneg hp1 v.coe_nonneg
  have hh := rpow_add_le (p/2) (a^2) ((p-1)*(v : ℝ)) (by linarith) (sq_nonneg a) hb
  rw [ha, ha, show 2*(p/2)=p by ring, show 2*(p/2-1)=p-2 by ring,
    Real.mul_rpow hp1 v.coe_nonneg] at hh
  refine hle.trans (hh.trans ?_)
  unfold constant
  apply add_le_add_right
  rw [mul_assoc (p/2 * (2 : ℝ)^(p/2-1))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    |a|^(p-2) * ((p-1)*(v : ℝ)) + (p-1)^(p/2)*(v : ℝ)^(p/2) =
        (p-1)*(|a|^(p-2)*v) + (p-1)^(p/2)*(v : ℝ)^(p/2) := by ring
    _ ≤ ((p-1)+(p-1)^(p/2))*(|a|^(p-2)*v + (v : ℝ)^(p/2)) := by
      rw [add_mul _ _ (|a|^(p-2)*v + (v : ℝ)^(p/2)), mul_add, mul_add]
      have h1 : 0 ≤ (p-1)*(v : ℝ)^(p/2) := by positivity
      have h2 : 0 ≤ (p-1)^(p/2)*(|a|^(p-2)*v) := by positivity
      linarith

end BCCK.GaussianIncrement
