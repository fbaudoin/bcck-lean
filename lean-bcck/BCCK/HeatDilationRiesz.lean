module
public import BCCK.RieszTimeDilation

/-! # Exact Riesz covariance under a simultaneous space and time dilation -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.HeatDilationRiesz
variable {X : Type*} [MeasurableSpace X]

/-- The literal Gamma-normalized kernel retains a scalar heat prefactor on positive time. -/
theorem kernel_smul (p q : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ t > 0, ∀ x y, q t x y = b * p t x y)
    (γ : ℝ) (x y : X) :
    RieszKernel.kernel γ q x y = ENNReal.ofReal b * RieszKernel.kernel γ p x y := by
  let f := fun t ↦ ENNReal.ofReal (t ^ (γ-1) * p t x y)
  have hrow : Measurable (fun t : ℝ ↦ p t x y) :=
    hp.comp (show Measurable (fun t : ℝ ↦ (t,x,y)) from measurable_id.prodMk measurable_const)
  have hm : Measurable f := by
    dsimp only [f]
    exact ((measurable_id.pow_const (γ-1)).mul hrow).ennreal_ofReal
  unfold RieszKernel.kernel
  change _ * (∫⁻ t in Ioi (0:ℝ), _) =
    ENNReal.ofReal b * (_ * (∫⁻ t in Ioi (0:ℝ), f t))
  have hr : (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (γ-1) * q t x y)) =
      ENNReal.ofReal b * ∫⁻ t in Ioi (0:ℝ), f t := by
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [h t ht x y, ← ENNReal.ofReal_mul hb]
    congr 1
    ring
  rw [hr]
  ac_rfl

/-- Exact scaling of the actual covariance, retaining even possible infinite values. -/
theorem kernel_dilated (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (S : X → X) (hS : Measurable S) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hscale : ∀ t > 0, ∀ x y, p (a*t) (S x) (S y) = b⁻¹*p t x y)
    (γ : ℝ) (x y : X) :
    RieszKernel.kernel γ p (S x) (S y) =
      ENNReal.ofReal (a^γ*b⁻¹) * RieszKernel.kernel γ p x y := by
  let q := fun t x y ↦ p t (S x) (S y)
  have hq : Measurable (fun z : ℝ × (X × X) ↦ q z.1 z.2.1 z.2.2) :=
    hp.comp (measurable_fst.prodMk ((hS.comp measurable_snd.fst).prodMk
      (hS.comp measurable_snd.snd)))
  have htime := RieszTimeDilation.kernel_eq q hq γ a ha x y
  have hspace := kernel_smul p (fun t ↦ q (a*t)) hp b⁻¹ (inv_pos.mpr hb).le hscale γ x y
  let k := ENNReal.ofReal (a^(-γ))
  let l := ENNReal.ofReal (a^γ)
  have he : k*l=1 := by
    dsimp only [k,l]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← Real.rpow_add ha,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  change RieszKernel.kernel γ q x y = _
  calc
    _ = l * (k * RieszKernel.kernel γ q x y) := by rw [← mul_assoc, mul_comm l k, he, one_mul]
    _ = l * (ENNReal.ofReal b⁻¹ * RieszKernel.kernel γ p x y) :=
      congrArg (l * ·) (htime.symm.trans hspace)
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]

/-- The source gasket covariance exponent is exactly (5^{2αn} 3^{-n}). -/
theorem gasket_covariance (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (n : ℤ) (S : X → X) (hS : Measurable S)
    (hscale : ∀ t > 0, ∀ x y, p (5^n*t) (S x) (S y) = (3:ℝ)^(-n)*p t x y)
    (α : ℝ) (x y : X) :
    RieszKernel.kernel (2*α) p (S x) (S y) =
      ENNReal.ofReal ((5:ℝ)^(2*α*n)*(3:ℝ)^(-n)) * RieszKernel.kernel (2*α) p x y := by
  have h := kernel_dilated p hp S hS ((5:ℝ)^n) ((3:ℝ)^n)
    (zpow_pos (by norm_num) _) (zpow_pos (by norm_num) _)
    (fun t ht u v ↦ by rw [← zpow_neg]; exact hscale t ht u v) (2*α) x y
  rw [← zpow_neg] at h
  rw [← Real.rpow_intCast_mul (by norm_num : 0 ≤ (5:ℝ))] at h
  simpa only [mul_comm (n:ℝ) (2*α)] using h

end BCCK.HeatDilationRiesz
