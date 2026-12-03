module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The exact Gamma normalization of a positive shifted-power integral -/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace PAM.MellinPowerIntegral

/-- The real beta integral is the original pair of positive Gamma factors. -/
theorem beta_identity (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have he : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
    push_cast
    rfl
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (by simpa using ha : 0 < (a : ℂ).re) (by simpa using hb : 0 < (b : ℂ).re)
  rw [he, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr
  apply (eq_div_iff (Real.Gamma_pos_of_pos (add_pos ha hb)).ne').mpr
  nlinarith

/-- The positive fractional-linear chart maps the unit interval onto positive time. -/
theorem chart_image : (fun u : ℝ ↦ u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact div_pos hu.1 (sub_pos.mpr hu.2)
  · intro ht
    change 0 < t at ht
    have htp : 1 + t ≠ 0 := by linarith
    refine ⟨t / (1 + t), ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    field_simp [htp]
    ring

/-- The exact change of variables, retaining the possible endpoint singularities. -/
theorem integral_unit_chart (a r : ℝ) :
    (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (-r)) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (r - a - 1) := by
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt (fun v : ℝ ↦ v / (1 - v)) ((1 - u)⁻¹ ^ 2) (Ioo 0 1) u := by
    have h := (hasDerivAt_id u).div ((hasDerivAt_const u 1).sub (hasDerivAt_id u))
      (sub_pos.mpr hu.2).ne'
    convert h.hasDerivWithinAt using 1
    · rfl
    · dsimp
      rw [inv_pow]
      ring
  have hinj : InjOn (fun u : ℝ ↦ u / (1 - u)) (Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have h := (div_eq_div_iff (sub_pos.mpr hu.2).ne' (sub_pos.mpr hv.2).ne').mp huv
    linarith
  rw [← chart_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  rw [abs_of_nonneg (sq_nonneg _), smul_eq_mul,
    show 1 + u / (1 - u) = (1 - u)⁻¹ by
      field_simp [(sub_pos.mpr hu.2).ne']; ring,
    Real.div_rpow hu.1.le (sub_pos.mpr hu.2).le,
    Real.inv_rpow (sub_pos.mpr hu.2).le, ← Real.rpow_neg (sub_pos.mpr hu.2).le,
    neg_neg, div_eq_mul_inv, ← Real.rpow_neg (sub_pos.mpr hu.2).le]
  have he : (1 - u)⁻¹ ^ 2 = (1 - u) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (sub_pos.mpr hu.2).le, Real.rpow_two, inv_pow]
  rw [he]
  rw [show r - a - 1 = (-2 : ℝ) + (-(a - 1)) + r by ring,
    Real.rpow_add (sub_pos.mpr hu.2), Real.rpow_add (sub_pos.mpr hu.2)]
  ring

/-- The full positive-time beta integral with the original Gamma ratio. -/
theorem integral_one_add (a r : ℝ) (ha : 0 < a) (har : a < r) :
    (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (-r)) =
      Real.Gamma a * Real.Gamma (r - a) / Real.Gamma r := by
  rw [integral_unit_chart, beta_identity a (r - a) ha (sub_pos.mpr har)]
  simp only [add_sub_cancel]

/-- Exact positive shift and scaling, with no endpoint truncation. -/
theorem integral_shift (a r b : ℝ) (ha : 0 < a) (har : a < r) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (t + b) ^ (-r)) =
      b ^ (a - r) * (Real.Gamma a * Real.Gamma (r - a) / Real.Gamma r) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (a - 1) * (t + b) ^ (-r)) 0 hb
  simp only [mul_zero, smul_eq_mul] at hscale
  have hi : (∫ t in Ioi (0 : ℝ), (b * t) ^ (a - 1) * (b * t + b) ^ (-r)) =
      (b ^ (a - 1) * b ^ (-r)) *
        ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (1 + t) ^ (-r) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [show b * t + b = b * (1 + t) by ring,
      Real.mul_rpow hb.le ht.le,
      Real.mul_rpow hb.le (by have ht0 : 0 < t := ht; linarith : 0 ≤ 1 + t)]
    ring
  have hp : b * (b ^ (a - 1) * b ^ (-r)) = b ^ (a - r) := by
    calc
      _ = (b ^ (1 : ℝ) * b ^ (a - 1)) * b ^ (-r) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hb, ← Real.rpow_add hb]; congr 1; ring
  rw [← hscale, hi, integral_one_add a r ha har, ← mul_assoc, hp]

/-- The source's normalized Gamma ratio for the shifted-power heat comparison. -/
theorem normalized_integral_shift (a r b : ℝ) (ha : 0 < a) (har : a < r) (hb : 0 < b) :
    (Real.Gamma a)⁻¹ * (∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (t + b) ^ (-r)) =
      b ^ (a - r) * Real.Gamma (r - a) / Real.Gamma r := by
  rw [integral_shift a r b ha har hb]
  field_simp

/-- The actual full shifted-power integrand is integrable. -/
theorem integrable_shift (a r b : ℝ) (ha : 0 < a) (har : a < r) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (t + b) ^ (-r)) (Ioi 0) := by
  by_contra hn
  have he := integral_shift a r b ha har hb
  rw [integral_undef hn] at he
  have hp : 0 < b ^ (a - r) * (Real.Gamma a * Real.Gamma (r - a) / Real.Gamma r) :=
    mul_pos (Real.rpow_pos_of_pos hb _) (div_pos
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos (sub_pos.mpr har)))
      (Real.Gamma_pos_of_pos (ha.trans har)))
  linarith

end PAM.MellinPowerIntegral
