module

public import BCCK.HeatProfileDilation
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Fractional powers controlled by a dilated original heat kernel -/

@[expose] public section
noncomputable section
namespace BCCK.HeatKernelFractionalPower

/-- The interpolation dilation depends only on the sub-Gaussian coefficients. -/
def dilation (q c C θ : ℝ) : ℝ := HeatProfileDilation.scale q (c*(1-θ)) C

/-- The prefactor of the fractional-power comparison is numerical. -/
def coefficient (r q c C θ : ℝ) : ℝ :=
  C^(1-θ) * HeatProfileDilation.constant r q (c*(1-θ)) c C

theorem one_le_dilation (q c C θ : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
    (hθ : θ < 1) : 1 ≤ dilation q c C θ :=
  HeatProfileDilation.one_le_scale q _ C hq (mul_pos hc (sub_pos.mpr hθ)) hC

theorem coefficient_pos (r q c C θ : ℝ) (hc : 0 < c) (hC : 0 < C) (hθ : θ < 1) :
    0 < coefficient r q c C θ :=
  mul_pos (Real.rpow_pos_of_pos hC _) (HeatProfileDilation.constant_pos r q _ c C
    (mul_pos hc (sub_pos.mpr hθ)) hc hC)

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hn : ∀ t > 0, ∀ x z, 0 ≤ p t x z)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))

include hq hc hC hn hlower hupper in
/-- The same explicit coefficients work for every kernel satisfying the displayed bounds. -/
theorem bound_fixed (θ : ℝ) (hθ1 : θ < 1) (t : ℝ) (ht : 0 < t) (x z : X) :
    p t x z ^ (1 - θ) ≤ coefficient r q c C θ * t ^ (θ * r) *
      p (dilation q c C θ * t) x z := by
  have ha : 0 < 1 - θ := sub_pos.mpr hθ1
  let A := HeatProfileDilation.constant r q (c*(1-θ)) c C
  let d := dilation q c C θ
  have hcomp := HeatProfileDilation.profile_bound p r dw q c C hq hc hC hlower
    (c*(1-θ)) (mul_pos hc ha) t ht x z
  have hnorm :
      (C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q))) ^ (1 - θ) =
        C ^ (1 - θ) * t ^ (θ * r) *
          (t ^ (-r) * Real.exp (-(c * (1 - θ) * (dist x z ^ dw / t) ^ q))) := by
    rw [Real.mul_rpow (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
      (Real.exp_pos _).le, Real.mul_rpow hC.le (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, ← Real.exp_mul]
    rw [show -r * (1 - θ) = θ * r + -r by ring, Real.rpow_add ht]
    rw [show -(c * (dist x z ^ dw / t) ^ q) * (1 - θ) =
      -(c * (1 - θ) * (dist x z ^ dw / t) ^ q) by ring]
    ring
  calc
    p t x z ^ (1 - θ) ≤
        (C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q))) ^ (1 - θ) :=
      Real.rpow_le_rpow (hn t ht x z) (hupper t ht x z) ha.le
    _ = _ := hnorm
    _ ≤ C ^ (1 - θ) * t ^ (θ * r) * (A * p (d * t) x z) :=
      mul_le_mul_of_nonneg_left hcomp
        (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg ht.le _))
    _ = _ := by
      change _ = (C^(1-θ)*A) * t^(θ*r) * p (d*t) x z
      ring

include hq hc hC hn hlower hupper in
/-- Constants are chosen before all positive times and pairs, with both source heat bounds. -/
theorem bound (θ : ℝ) (_hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ t > 0, ∀ x z,
      p t x z ^ (1 - θ) ≤ B * t ^ (θ * r) * p (d * t) x z :=
  ⟨coefficient r q c C θ, coefficient_pos r q c C θ hc hC hθ1,
    dilation q c C θ, one_le_dilation q c C θ hq hc hC hθ1,
    bound_fixed p r dw q c C hq hc hC hn hlower hupper θ hθ1⟩

end BCCK.HeatKernelFractionalPower
