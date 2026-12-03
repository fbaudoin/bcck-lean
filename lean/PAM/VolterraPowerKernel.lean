module

public import PAM.VolterraLaplace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Integrable singular power kernels for the Volterra/Laplace interface

The exponent can be negative. Its only restriction is `-1 < a`, corresponding
to `1 + 2 * alpha - d_h / d_w > 0` in the BCCK two-heat-row estimate.
This proves the time-kernel prerequisites, not the continuum spatial estimate.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace PAM.VolterraPowerKernel

/-- The positive-time power kernel with an arbitrary harmless zero endpoint value. -/
def kernel (a : ℝ) : ℝ → ℝ := (Ioi 0).indicator (fun r ↦ r ^ a)

/-- The singular power kernel is measurable. -/
theorem measurable_kernel (a : ℝ) : Measurable (kernel a) := by
  exact (measurable_id.pow_const a).indicator measurableSet_Ioi

/-- Its values are nonnegative, without a bound at zero. -/
theorem kernel_nonneg (a r : ℝ) : 0 ≤ kernel a r := by
  classical
  by_cases hr : 0 < r
  · rw [kernel, indicator_of_mem hr]
    exact Real.rpow_nonneg hr.le _
  · simp only [kernel, indicator_of_notMem (show r ∉ Ioi 0 from hr), le_refl]

/-- Every positive exponential rate makes an integrable singular power integrable. -/
theorem integrable_laplace (a ρ : ℝ) (ha : -1 < a) (hρ : 0 < ρ) :
    IntegrableOn (fun r ↦ Real.exp (-ρ * r) * kernel a r) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow ha (p := 1) zero_lt_one hρ
  apply h.congr_fun _ measurableSet_Ioi
  intro r hr
  dsimp only
  rw [kernel, indicator_of_mem hr, Real.rpow_one]
  exact mul_comm _ _

/-- The original near-zero singularity is locally integrable. -/
theorem integrableOn_kernel (a t : ℝ) (ha : -1 < a) (ht : 0 ≤ t) :
    IntegrableOn (kernel a) (Ioc 0 t) :=
  VolterraLaplace.integrableOn_of_integrable_laplace _ 1 t ht
    (integrable_laplace a 1 ha zero_lt_one)

/-- Its exact Laplace integral has the source's Gamma normalization. -/
theorem laplace_eq (a ρ : ℝ) (ha : -1 < a) (hρ : 0 < ρ) :
    VolterraLaplace.laplace (kernel a) ρ = (1 / ρ) ^ (a + 1) * Real.Gamma (a + 1) := by
  rw [VolterraLaplace.laplace]
  calc
    _ = ∫ r : ℝ in Ioi 0, r ^ ((a + 1) - 1) * Real.exp (-(ρ * r)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [kernel, indicator_of_mem hr, add_sub_cancel_right, neg_mul]
      exact mul_comm _ _
    _ = _ := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hρ

/-- The checked convolution iteration accepts the singular kernel itself. -/
theorem iterate_le (a ρ : ℝ) (ha : -1 < a) (hρ : 0 < ρ)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    VolterraLaplace.iterate (kernel a) n t ≤ Real.exp (ρ * t) *
      ((1 / ρ) ^ (a + 1) * Real.Gamma (a + 1)) ^ n := by
  rw [← laplace_eq a ρ ha hρ]
  exact VolterraLaplace.iterate_le _ ρ hρ.le (measurable_kernel a)
    (fun r _ ↦ kernel_nonneg a r) (fun t ht ↦ integrableOn_kernel a t ha ht)
    (integrable_laplace a ρ ha hρ) n t ht

end PAM.VolterraPowerKernel
