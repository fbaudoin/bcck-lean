module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Short/long time control of the Riesz potential of a bounded integrable test

This is the exact scalar estimate in BCCK `eq:G-integrable`, before inserting
heat-action L∞ contraction and its L¹ upper bound. The original Gamma factor
is retained. No finite total measure or bounded spatial covariance is needed.
-/

@[expose] public section

open MeasureTheory Set

namespace BCCK.RieszTestIntegral

/-- Genuine integrability and exact bound from the separate small/large time estimates. -/
theorem bound (γ r A B : ℝ) (hγ : 0 < γ) (hγr : γ < r) (F : ℝ → ℝ)
    (hF : Measurable F) (hn : ∀ t > 0, 0 ≤ F t)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, F t ≤ A)
    (hl : ∀ t > 1, F t ≤ B * t ^ (-r)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * F t) ≤ A / γ + B / (r - γ) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (γ - 1) * F t) volume :=
    ((measurable_id.pow_const (γ - 1)).mul hF).aestronglyMeasurable
  have hi₀ : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1)) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hilong : IntegrableOn (fun t : ℝ ↦ t ^ (γ - r - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hsmall : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioc 0 1) := by
    apply (hi₀.const_mul A).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hn t ht.1))]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hs t ht) (Real.rpow_nonneg ht.1.le (γ - 1))
  have hlarge : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioi 1) := by
    apply (hilong.const_mul B).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht₀.le _) (hn t ht₀))]
    have h := mul_le_mul_of_nonneg_left (hl t ht) (Real.rpow_nonneg ht₀.le (γ - 1))
    rw [show γ - r - 1 = (γ - 1) + (-r) by ring, Real.rpow_add ht₀]
    convert h using 1; ring
  have hunit : (∫ t in Ioc (0 : ℝ) 1, t ^ (γ - 1)) = 1 / γ := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow hγ.ne']
  have htail : (∫ t in Ioi (1 : ℝ), t ^ (γ - r - 1)) = 1 / (r - γ) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp
    rw [show r - γ = -(γ - r) by ring, inv_neg]
    simp [div_eq_mul_inv]
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hsmall.union hlarge
  refine ⟨hi, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hsmall hlarge]
  have hs' := integral_mono_ae hsmall (hi₀.const_mul A) (show ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      t ^ (γ - 1) * F t ≤ A * t ^ (γ - 1) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hs t ht) (Real.rpow_nonneg ht.1.le (γ - 1)))
  have hl' := integral_mono_ae hlarge (hilong.const_mul B) (show ∀ᵐ t ∂volume.restrict (Ioi 1),
      t ^ (γ - 1) * F t ≤ B * t ^ (γ - r - 1) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have h := mul_le_mul_of_nonneg_left (hl t ht) (Real.rpow_nonneg ht₀.le (γ - 1))
    rw [show γ - r - 1 = (γ - 1) + (-r) by ring, Real.rpow_add ht₀]
    convert h using 1; ring)
  rw [integral_const_mul, hunit] at hs'
  rw [integral_const_mul, htail] at hl'
  simpa only [div_eq_mul_inv, one_div, one_mul] using add_le_add hs' hl'

/-- The original positive-order Gamma normalization in `eq:G-integrable`. -/
theorem normalized_bound (γ r A B : ℝ) (hγ : 0 < γ) (hγr : γ < r) (F : ℝ → ℝ)
    (hF : Measurable F) (hn : ∀ t > 0, 0 ≤ F t)
    (hs : ∀ t ∈ Ioc (0 : ℝ) 1, F t ≤ A)
    (hl : ∀ t > 1, F t ≤ B * t ^ (-r)) :
    (Real.Gamma γ)⁻¹ * (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * F t) ≤
      (Real.Gamma γ)⁻¹ * (A / γ + B / (r - γ)) :=
  mul_le_mul_of_nonneg_left (bound γ r A B hγ hγr F hF hn hs hl).2
    (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)).le

end BCCK.RieszTestIntegral
