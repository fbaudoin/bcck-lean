module
public import BCCK.HeatExponentialEnergy
public import BCCK.RieszHeatRows
public import BCCK.SourceHeatKernelProperties

/-! # Ordinary signed heat-row covariance against a bounded mixed expectation -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredPicardRealRow

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C)

include heat hu hγ hγr hC in
/-- The actual bounded mixed expectation is integrated against the genuine heat-row covariance. -/
theorem abs_integral_le (t : ℝ) (ht : 0 < t) (x : X)
    (F : X × X → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ q, |F q| ≤ M) :
    |∫ y, ∫ z, p t x y * p t x z * (RieszKernel.kernel (2*γ) p y z).toReal * F (y,z) ∂μ ∂μ| ≤
      M * (HeatExponentialEnergy.coefficient γ r C * t^(2*γ-r)) := by
  let g := RieszHeatRows.testRow μ p heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C hu γ hγ hγr t ht x
  let w : X × X → ℝ := fun q ↦ p t x q.1 * p t x q.2 * (RieszKernel.kernel (2*γ) p q.1 q.2).toReal
  have hw : Integrable w (μ.prod μ) :=
    RieszSobolev.integrable_covariance μ γ p heat.measurable hγ heat.nonneg heat.symmetric heat.chapman g g
  have hm : Measurable w := by
    have hrow : Measurable (p t x) := g.property.1
    exact ((hrow.comp measurable_fst).mul (hrow.comp measurable_snd)).mul
      (RieszKernel.measurable (2*γ) p heat.measurable).ennreal_toReal
  have hnon (q : X × X) : 0 ≤ w q :=
    mul_nonneg (mul_nonneg (heat.nonneg t ht x q.1) (heat.nonneg t ht x q.2)) ENNReal.toReal_nonneg
  have hW : Integrable (fun q ↦ w q * F q) (μ.prod μ) := by
    apply (hw.mul_const M).mono' (hm.mul hF).aestronglyMeasurable
    exact Eventually.of_forall fun q ↦ by
      change |w q * F q| ≤ w q * M
      rw [abs_mul, abs_of_nonneg (hnon q)]
      exact mul_le_mul_of_nonneg_left (h q) (hnon q)
  have hrow : (∫ q, w q ∂μ.prod μ) ≤
      HeatExponentialEnergy.coefficient γ r C * t^(2*γ-r) := by
    rw [integral_prod _ hw]
    change (∫ y, ∫ z, p t x y * p t x z * (RieszKernel.kernel (2*γ) p y z).toReal ∂μ ∂μ) ≤ _
    rw [RieszHeatRows.real_covariance μ p heat.measurable heat.nonneg heat.symmetric heat.chapman
      r C hu (2*γ) (mul_pos two_pos hγ) hγr hC t t ht ht x x,
      RieszHeatRows.shifted_toReal p heat.measurable heat.nonneg r C hu (2*γ)
        (mul_pos two_pos hγ) hγr hC (t+t) (add_pos ht ht) x x, ← two_mul t,
      ← RieszHeatRows.norm_row_sq_eq μ p heat.measurable heat.nonneg heat.mass heat.symmetric
        heat.chapman r C hu γ hγ hγr hC t ht x]
    have he := RieszHeatRows.norm_row_sq_le μ p heat.measurable heat.nonneg heat.mass heat.symmetric
      heat.chapman r C hu γ hγ hγr hC t ht x
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le] at he
    simpa only [HeatExponentialEnergy.coefficient, mul_assoc] using he
  change |∫ y, ∫ z, w (y,z) * F (y,z) ∂μ ∂μ| ≤ _
  rw [← integral_prod _ hW]
  calc
    _ ≤ ∫ q, |w q * F q| ∂μ.prod μ := abs_integral_le_integral_abs
    _ ≤ ∫ q, w q * M ∂μ.prod μ := by
      apply integral_mono hW.abs (hw.mul_const M)
      intro q
      change |w q * F q| ≤ w q * M
      rw [abs_mul,abs_of_nonneg (hnon q)]
      exact mul_le_mul_of_nonneg_left (h q) (hnon q)
    _ ≤ _ := by
      rw [integral_mul_const,mul_comm _ M]
      exact mul_le_mul_of_nonneg_left hrow hM

end BCCK.ColoredPicardRealRow
