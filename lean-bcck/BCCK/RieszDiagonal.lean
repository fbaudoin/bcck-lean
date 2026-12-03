module

public import BCCK.RieszKernel

/-! # Infinite diagonal of the extended Riesz time kernel

The all-scale diagonal heat lower bound forces a genuinely infinite positive
Riesz integral. It is not replaced by the default real Bochner integral of a
nonintegrable function. This is a dependency of BCCK's diagonal statement in
`lem:Kernel-2alpha-correspondence` and its singular covariance convention.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace BCCK.RieszDiagonal

/-- Every full positive-time power has infinite nonnegative integral. -/
theorem lintegral_power (a : ℝ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ a)) = ∞ := by
  by_contra hn
  apply not_integrableOn_Ioi_rpow a
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_id.pow_const a).aestronglyMeasurable ?_).mp hn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Real.rpow_nonneg ht.le a

/-- A positive all-scale diagonal heat lower bound gives actual infinite Riesz covariance. -/
theorem kernel_eq_top {X : Type*} (p : ℝ → X → X → ℝ)
    (γ r c : ℝ) (hγ : 0 < γ) (hc : 0 < c) (x : X)
    (hlower : ∀ t > 0, c * t ^ (-r) ≤ p t x x) :
    RieszKernel.kernel γ p x x = ∞ := by
  have hle : ENNReal.ofReal c *
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1 - r))) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1) * p t x x) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal c) _ (by finiteness)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left (hlower t ht) (Real.rpow_nonneg ht.le (γ - 1))
    have he : t ^ (γ - 1 - r) = t ^ (γ - 1) * t ^ (-r) := by
      rw [← Real.rpow_add ht]
      congr 1
    rw [he]
    convert h using 1; ring
  rw [lintegral_power, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hle
  have hi : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (γ - 1) * p t x x)) = ∞ :=
    top_le_iff.mp hle
  rw [RieszKernel.kernel, hi]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.Gamma_pos_of_pos hγ))).ne'

end BCCK.RieszDiagonal
