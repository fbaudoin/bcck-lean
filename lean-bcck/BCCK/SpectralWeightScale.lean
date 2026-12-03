module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Positive frequency normalization preserves the spectral integrability test -/

@[expose] public section
open MeasureTheory Filter
noncomputable section

namespace BCCK.SpectralWeightScale

/-- A positive constant multiplying the quadratic argument of the Bessel
weight gives an equivalent integrability condition for a nonpositive exponent. -/
theorem integrable_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (L : X → ℝ) (hL : Measurable L) (hL₀ : ∀ x, 0 ≤ L x)
    (c q : ℝ) (hc : 0 < c) (hq : q ≤ 0) :
    Integrable (fun x ↦ (1+c*L x)^q) μ ↔ Integrable (fun x ↦ (1+L x)^q) μ := by
  let a := min 1 c
  let b := max 1 c
  have ha : 0 < a := lt_min one_pos hc
  have hb : 0 < b := one_pos.trans_le (le_max_left _ _)
  have h₁ (x : X) : 0 < 1 + L x := by linarith [hL₀ x]
  have h₂ (x : X) : 0 < 1 + c * L x := by linarith [mul_nonneg hc.le (hL₀ x)]
  have hlo (x : X) : a*(1+L x) ≤ 1+c*L x := by
    rw [mul_add,mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (hL₀ x))
  have hhi (x : X) : 1+c*L x ≤ b*(1+L x) := by
    rw [mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (hL₀ x))
  constructor
  · intro h
    apply (h.const_mul (b^(-q))).mono' ((measurable_const.add hL).pow_const _).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖(1+L x)^q‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₁ x).le _)]
    have he := Real.rpow_le_rpow_of_nonpos (h₂ x) (hhi x) hq
    rw [Real.mul_rpow hb.le (h₁ x).le] at he
    rw [Real.rpow_neg hb.le, mul_comm,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hb q)).mpr
    rw [mul_comm]
    exact he
  · intro h
    apply (h.const_mul (a^q)).mono'
      ((measurable_const.add (measurable_const.mul hL)).pow_const _).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖(1+c*L x)^q‖ ≤ _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (h₂ x).le _)]
    have he := Real.rpow_le_rpow_of_nonpos (mul_pos ha (h₁ x)) (hlo x) hq
    rwa [Real.mul_rpow ha.le (h₁ x).le] at he

end BCCK.SpectralWeightScale
