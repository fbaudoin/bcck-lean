module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Scalar off-diagonal Riesz integrals

The time integration in `lem:fractional-laplacian-kernel-existence-and-bound`
reduces to a negative power times a small-time exponential. This computes that
scalar integral exactly. It does not supply the heat kernel or its spatial
bounds, and it does not identify unbounded spectral operators.
-/

@[expose] public section

open MeasureTheory Set

namespace BCCK.RieszScalarIntegral

/-- Exact inverse-power substitution for the off-diagonal time integral. -/
theorem integral (a q c : ℝ) (ha : 0 < a) (hq : 0 < q) (hc : 0 < c) :
    (∫ t in Ioi (0 : ℝ), t ^ (-a - 1) * Real.exp (-(c * t ^ (-q)))) =
      (1 / c) ^ (a / q) * Real.Gamma (a / q) / q := by
  have hchart := integral_comp_rpow_Ioi
    (fun u : ℝ ↦ u ^ (a / q - 1) * Real.exp (-(c * u)))
    (p := -q) (neg_ne_zero.mpr hq.ne')
  have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (|-q| * t ^ (-q - 1)) *
        ((t ^ (-q)) ^ (a / q - 1) * Real.exp (-(c * t ^ (-q)))) =
      q * (t ^ (-a - 1) * Real.exp (-(c * t ^ (-q)))) := by
    rw [abs_neg, abs_of_pos hq, ← Real.rpow_mul ht.le]
    have hex : (-q - 1) + (-q) * (a / q - 1) = -a - 1 := by
      field_simp
      ring
    rw [mul_assoc, ← mul_assoc (t ^ _) (t ^ _), ← Real.rpow_add ht, hex]
  have hleft :
      (∫ t in Ioi (0 : ℝ), (|-q| * t ^ (-q - 1)) •
        ((t ^ (-q)) ^ (a / q - 1) * Real.exp (-(c * t ^ (-q))))) =
      q * ∫ t in Ioi (0 : ℝ), t ^ (-a - 1) * Real.exp (-(c * t ^ (-q))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ he t ht)
  rw [hleft, Real.integral_rpow_mul_exp_neg_mul_Ioi (div_pos ha hq) hc] at hchart
  exact (eq_div_iff hq.ne').mpr (by simpa only [mul_comm] using hchart)

/-- Exact spatial/time scale dependence before substituting geometric dimensions. -/
theorem integral_scaled (a q c b : ℝ) (ha : 0 < a) (hq : 0 < q)
    (hc : 0 < c) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), t ^ (-a - 1) * Real.exp (-(c * (b / t) ^ q))) =
      b ^ (-a) * ((1 / c) ^ (a / q) * Real.Gamma (a / q) / q) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (-a - 1) * Real.exp (-(c * (b / t) ^ q))) 0 hb
  simp only [mul_zero, smul_eq_mul] at hscale
  have hinner :
      (∫ t in Ioi (0 : ℝ), (b * t) ^ (-a - 1) *
        Real.exp (-(c * (b / (b * t)) ^ q))) =
      b ^ (-a - 1) * ∫ t in Ioi (0 : ℝ),
        t ^ (-a - 1) * Real.exp (-(c * t ^ (-q))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [Real.mul_rpow hb.le ht.le,
      show b / (b * t) = t⁻¹ by field_simp,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    ring
  rw [← hscale, hinner, integral a q c ha hq hc, ← mul_assoc]
  congr 1
  calc
    b * b ^ (-a - 1) = b ^ (1 : ℝ) * b ^ (-a - 1) := by rw [Real.rpow_one]
    _ = b ^ (-a) := by rw [← Real.rpow_add hb]; congr 1; ring

/-- The off-diagonal comparison integral is genuinely integrable at both endpoints. -/
theorem integrable (a q c : ℝ) (ha : 0 < a) (hq : 0 < q) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-a - 1) * Real.exp (-(c * t ^ (-q)))) (Ioi 0) := by
  by_contra hn
  have h := integral a q c ha hq hc
  rw [integral_undef hn] at h
  have hp : 0 < (1 / c) ^ (a / q) * Real.Gamma (a / q) / q :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hc) _)
      (Real.Gamma_pos_of_pos (div_pos ha hq))) hq
  linarith

/-- Exact dimension-normalized Riesz power from a sub-Gaussian time profile.
The constants depend on dimensions, order and heat-bound coefficient, never distance. -/
theorem subGaussian_integral (dh dw γ c : ℝ) (hdw : 1 < dw)
    (hγ : 0 < γ) (hγr : γ < dh / dw) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 0 < D →
      (Real.Gamma γ)⁻¹ * (∫ t in Ioi (0 : ℝ),
        t ^ (γ - 1) * (t ^ (-dh / dw) *
          Real.exp (-(c * (D ^ dw / t) ^ (1 / (dw - 1)))))) =
            C * D ^ (γ * dw - dh) := by
  let a := dh / dw - γ
  let q := 1 / (dw - 1)
  have ha : 0 < a := sub_pos.mpr hγr
  have hq : 0 < q := one_div_pos.mpr (sub_pos.mpr hdw)
  let A := (1 / c) ^ (a / q) * Real.Gamma (a / q) / q
  have hA : 0 < A := div_pos
    (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hc) _)
      (Real.Gamma_pos_of_pos (div_pos ha hq))) hq
  refine ⟨(Real.Gamma γ)⁻¹ * A,
    mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)) hA, ?_⟩
  intro D hD
  have he :
      (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * (t ^ (-dh / dw) *
        Real.exp (-(c * (D ^ dw / t) ^ q)))) =
      ∫ t in Ioi (0 : ℝ), t ^ (-a - 1) *
        Real.exp (-(c * (D ^ dw / t) ^ q)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← mul_assoc, ← Real.rpow_add ht]
    congr 2
    dsimp [a]
    ring
  have hp : (D ^ dw) ^ (-a) = D ^ (γ * dw - dh) := by
    rw [← Real.rpow_mul hD.le]
    congr 1
    dsimp [a]
    field_simp
    ring
  change (Real.Gamma γ)⁻¹ * _ = _
  rw [he, integral_scaled a q c (D ^ dw) ha hq hc (Real.rpow_pos_of_pos hD _), hp]
  dsimp only [A]
  ring

/-- The full distance-scaled sub-Gaussian Riesz profile is absolutely time-integrable. -/
theorem integrable_subGaussian (dh dw γ c D : ℝ) (hdw : 1 < dw)
    (hγ : 0 < γ) (hγr : γ < dh / dw) (hc : 0 < c) (hD : 0 < D) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * (t ^ (-dh / dw) *
      Real.exp (-(c * (D ^ dw / t) ^ (1 / (dw - 1)))))) (Ioi 0) := by
  obtain ⟨C, hC, he⟩ := subGaussian_integral dh dw γ c hdw hγ hγr hc
  by_contra hn
  have h := he D hD
  rw [integral_undef hn, mul_zero] at h
  have hp := mul_pos hC (Real.rpow_pos_of_pos hD (γ * dw - dh))
  linarith

end BCCK.RieszScalarIntegral
