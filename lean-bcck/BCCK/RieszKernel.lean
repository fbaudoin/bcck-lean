module

public import BCCK.RieszScalarIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The extended-real Riesz kernel of an actual heat profile

`def:fractional-laplacian-kernel` is implemented by a positive-time integral,
retaining infinite values. Positive order is required when identifying its
Gamma normalization with a real integral. White noise is a separate L² form.
The heat-profile hypotheses used below are explicit; no bounded generator or
bounded diagonal covariance is introduced.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BCCK.RieszKernel

variable {X : Type*} [MeasurableSpace X]

/-- The actual Gamma-normalized extended Riesz time integral. -/
def kernel (γ : ℝ) (p : ℝ → X → X → ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.Gamma γ)⁻¹) *
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1) * p t x y)

omit [MeasurableSpace X] in
/-- Heat symmetry passes to the extended kernel, including infinite values. -/
theorem symmetric (γ : ℝ) (p : ℝ → X → X → ℝ)
    (hp : ∀ t x y, p t x y = p t y x) (x y : X) :
    kernel γ p x y = kernel γ p y x := by
  simp only [kernel, hp]

/-- A jointly measurable heat profile yields a jointly measurable extended Riesz kernel. -/
theorem measurable (γ : ℝ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2)) :
    Measurable (Function.uncurry (kernel γ p)) := by
  have hm : Measurable (fun z : (X × X) × ℝ ↦
      ENNReal.ofReal (z.2 ^ (γ - 1) * p z.2 z.1.1 z.1.2)) :=
    ((measurable_snd.pow_const (γ - 1)).mul
      (hp.comp (measurable_snd.prodMk measurable_fst))).ennreal_ofReal
  exact measurable_const.mul hm.lintegral_prod_right

/-- The weighted heat integral is absolutely integrable under its actual off-diagonal bound. -/
theorem integrable_weighted (dh dw γ c C D : ℝ) (p : ℝ → ℝ)
    (hdw : 1 < dw) (hγ : 0 < γ) (hγr : γ < dh / dw) (hc : 0 < c)
    (hD : 0 < D) (hp : Measurable p) (hn : ∀ t > 0, 0 ≤ p t)
    (hu : ∀ t > 0, p t ≤ C * (t ^ (-dh / dw) *
      Real.exp (-(c * (D ^ dw / t) ^ (1 / (dw - 1)))))) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * p t) (Ioi 0) := by
  have hi := RieszScalarIntegral.integrable_subGaussian dh dw γ c D hdw hγ hγr hc hD
  apply (hi.const_mul C).mono'
    ((measurable_id.pow_const (γ - 1)).mul hp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  dsimp only [Pi.mul_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht.le _) (hn t ht))]
  have h := mul_le_mul_of_nonneg_left (hu t ht) (Real.rpow_nonneg ht.le (γ - 1))
  convert h using 1; ring

omit [MeasurableSpace X] in
/-- For nonnegative integrable heat rows, the extended kernel has the exact real value. -/
theorem eq_of_integrable (γ : ℝ) (hγ : 0 < γ) (p : ℝ → X → X → ℝ) (x y : X)
    (hp : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * p t x y) (Ioi 0))
    (hn : ∀ t > 0, 0 ≤ p t x y) :
    kernel γ p x y = ENNReal.ofReal
      ((Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * p t x y) := by
  rw [kernel, ENNReal.ofReal_mul (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le]
  congr 1
  symm
  apply ofReal_integral_eq_lintegral_ofReal hp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (hn t ht)

/-- Two-sided off-diagonal Riesz bounds from the literal source heat estimates.
The two positive constants are fixed before the endpoints. Infinite diagonal
values are not replaced by a bounded real covariance. -/
theorem two_sided [MetricSpace X] (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (dh dw γ c C : ℝ) (hdw : 1 < dw) (hγ : 0 < γ) (hγr : γ < dh / dw)
    (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ t > 0, ∀ x y : X,
      c * (t ^ (-dh / dw) * Real.exp (-(C *
        (dist x y ^ dw / t) ^ (1 / (dw - 1))))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y : X,
      p t x y ≤ C * (t ^ (-dh / dw) * Real.exp (-(c *
        (dist x y ^ dw / t) ^ (1 / (dw - 1)))))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x y : X, x ≠ y →
      ENNReal.ofReal (a * dist x y ^ (γ * dw - dh)) ≤ kernel γ p x y ∧
      kernel γ p x y ≤ ENNReal.ofReal (b * dist x y ^ (γ * dw - dh)) := by
  obtain ⟨A, hA, heA⟩ := RieszScalarIntegral.subGaussian_integral dh dw γ c hdw hγ hγr hc
  obtain ⟨B, hB, heB⟩ := RieszScalarIntegral.subGaussian_integral dh dw γ C hdw hγ hγr hC
  refine ⟨c * B, C * A, mul_pos hc hB, mul_pos hC hA, ?_⟩
  intro x y hxy
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hpm : Measurable (fun t ↦ p t x y) :=
    hp.comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : ℝ ↦ (x, y))))
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ p t x y :=
    (mul_nonneg hc.le (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)).trans
      (hlower t ht x y)
  have hi := integrable_weighted dh dw γ c C (dist x y) (fun t ↦ p t x y)
    hdw hγ hγr hc hd hpm hn (fun t ht ↦ hupper t ht x y)
  have hiA := RieszScalarIntegral.integrable_subGaussian dh dw γ c (dist x y)
    hdw hγ hγr hc hd
  have hiB := RieszScalarIntegral.integrable_subGaussian dh dw γ C (dist x y)
    hdw hγ hγr hC hd
  rw [eq_of_integrable γ hγ p x y hi hn]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        c * (t ^ (γ - 1) * (t ^ (-dh / dw) * Real.exp (-(C *
          (dist x y ^ dw / t) ^ (1 / (dw - 1)))))) ≤ t ^ (γ - 1) * p t x y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := mul_le_mul_of_nonneg_left (hlower t ht x y)
        (Real.rpow_nonneg ht.le (γ - 1))
      convert h using 1; ring
    have hl := integral_mono_ae (hiB.const_mul c) hi hle
    have h := mul_le_mul_of_nonneg_left hl (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le
    rw [integral_const_mul] at h
    have he := congrArg (fun z : ℝ ↦ c * z) (heB (dist x y) hd)
    nlinarith
  · apply ENNReal.ofReal_le_ofReal
    have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        t ^ (γ - 1) * p t x y ≤
        C * (t ^ (γ - 1) * (t ^ (-dh / dw) * Real.exp (-(c *
          (dist x y ^ dw / t) ^ (1 / (dw - 1)))))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h := mul_le_mul_of_nonneg_left (hupper t ht x y)
        (Real.rpow_nonneg ht.le (γ - 1))
      convert h using 1; ring
    have hu := integral_mono_ae hi (hiA.const_mul C) hle
    have h := mul_le_mul_of_nonneg_left hu (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le
    rw [integral_const_mul] at h
    have he := congrArg (fun z : ℝ ↦ C * z) (heA (dist x y) hd)
    nlinarith

end BCCK.RieszKernel
