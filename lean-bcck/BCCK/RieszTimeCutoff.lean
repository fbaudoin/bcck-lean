module
public import BCCK.RieszTestIntegral
/-! # Exact positive-order Riesz heat-time split at every positive cutoff

Both endpoint integrability statements and the exact two powers are proved.
The source ball application uses cutoff R^dw; no geometric estimate is assumed here.
-/

@[expose] public section
open MeasureTheory Set
namespace BCCK.RieszTimeCutoff
theorem bound (γ r A B a : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hγr : γ < r) (F : ℝ → ℝ)
    (hF : Measurable F) (hn : ∀ t > 0, 0 ≤ F t)
    (hs : ∀ t ∈ Ioc (0 : ℝ) a, F t ≤ A)
    (hl : ∀ t > a, F t ≤ B * t ^ (-r)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * F t) ≤ A * a^γ / γ + B * a^(γ-r) / (r - γ) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (γ - 1) * F t) volume :=
    ((measurable_id.pow_const (γ - 1)).mul hF).aestronglyMeasurable
  have hi₀ : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1)) (Ioc 0 a) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr (by linarith)
  have hilong : IntegrableOn (fun t : ℝ ↦ t ^ (γ - r - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  have hsmall : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioc 0 a) := by
    apply (hi₀.const_mul A).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hn t ht.1))]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hs t ht) (Real.rpow_nonneg ht.1.le (γ - 1))
  have hlarge : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioi a) := by
    apply (hilong.const_mul B).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ha.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht₀.le _) (hn t ht₀))]
    have h := mul_le_mul_of_nonneg_left (hl t ht) (Real.rpow_nonneg ht₀.le (γ - 1))
    rw [show γ - r - 1 = (γ - 1) + (-r) by ring, Real.rpow_add ht₀]
    convert h using 1; ring
  have hunit : (∫ t in Ioc (0 : ℝ) a, t ^ (γ - 1)) = a^γ / γ := by
    rw [← intervalIntegral.integral_of_le ha.le,
      integral_rpow (Or.inl (by linarith))]
    simp only [Real.zero_rpow hγ.ne', sub_zero, show γ - 1 + 1 = γ by ring]
  have htail : (∫ t in Ioi a, t ^ (γ - r - 1)) = a^(γ-r) / (r - γ) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) ha]
    rw [show γ-r-1+1=γ-r by ring]
    rw [show r - γ = -(γ - r) by ring, div_neg]
    simp only [div_eq_mul_inv]
    ring
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * F t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (ha.le)]
    exact hsmall.union hlarge
  refine ⟨hi, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (ha.le),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hsmall hlarge]
  have hs' := integral_mono_ae hsmall (hi₀.const_mul A) (show ∀ᵐ t ∂volume.restrict (Ioc 0 a),
      t ^ (γ - 1) * F t ≤ A * t ^ (γ - 1) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hs t ht) (Real.rpow_nonneg ht.1.le (γ - 1)))
  have hl' := integral_mono_ae hlarge (hilong.const_mul B) (show ∀ᵐ t ∂volume.restrict (Ioi a),
      t ^ (γ - 1) * F t ≤ B * t ^ (γ - r - 1) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := ha.trans ht
    have h := mul_le_mul_of_nonneg_left (hl t ht) (Real.rpow_nonneg ht₀.le (γ - 1))
    rw [show γ - r - 1 = (γ - 1) + (-r) by ring, Real.rpow_add ht₀]
    convert h using 1; ring)
  rw [integral_const_mul, hunit] at hs'
  rw [integral_const_mul, htail] at hl'
  simpa only [div_eq_mul_inv, one_div, one_mul, mul_assoc] using add_le_add hs' hl'


end BCCK.RieszTimeCutoff
