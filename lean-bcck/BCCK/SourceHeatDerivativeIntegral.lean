module
public import BCCK.HeatKernelTimeIncrement
public import BCCK.SourceHeatAnalyticity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The integral of the actual absolute time derivative bounds time increments -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.SourceHeatDerivativeIntegral

private theorem derivative_integral (f : ℝ → ℝ) (r A s t : ℝ) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hs : 0 < s) (hst : s ≤ t)
    (hdiff : ∀ u > 0, DifferentiableAt ℝ f u)
    (hcont : ContinuousOn (deriv f) (Ioi 0))
    (hbound : ∀ u > 0, |deriv f u| ≤ A * u ^ (-1 - r)) :
    |f t - f s| ≤ ∫ u in s..t, |deriv f u| ∧
      (∫ u in s..t, |deriv f u|) ≤ A * ((t - s) / s) * s ^ (-r) := by
  have hsubset : Icc s t ⊆ Ioi (0 : ℝ) := fun _ hu => hs.trans_le hu.1
  have habs : IntervalIntegrable (fun u => |deriv f u|) volume s t :=
    ((hcont.mono hsubset).abs).intervalIntegrable_of_Icc hst
  have hint : IntervalIntegrable (deriv f) volume s t := (hcont.mono hsubset).intervalIntegrable_of_Icc hst
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun u hu => hdiff u (hsubset (by simpa only [uIcc_of_le hst] using hu))) hint
  constructor
  · rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hst
  · calc
      _ ≤ ∫ _ in s..t, A * s ^ (-1 - r) :=
        intervalIntegral.integral_mono_on hst habs intervalIntegrable_const (fun u hu =>
          (hbound u (hsubset hu)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hs hu.1 (by linarith)) hA))
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show -1 - r = (-1 : ℝ) + (-r) by ring, Real.rpow_add hs,
          Real.rpow_neg_one, div_eq_mul_inv]
        ring

/-- The original derivative is integrated over the entire compact positive-time interval. -/
theorem bound {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
    (r C : ℝ) (hr : 0 ≤ r) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
    (T : SourceHeatKernelProperties.SemigroupData μ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ s t, 0 < s → s ≤ t → ∀ x z,
      |p t x z - p s x z| ≤ (∫ u in s..t, |deriv (fun v ↦ p v x z) u|) ∧
      (∫ u in s..t, |deriv (fun v ↦ p v x z) u|) ≤ A * ((t - s) / s) * s ^ (-r) := by
  obtain ⟨A, hA, hbound⟩ :=
    (SourceHeatKernelTimeDerivative.regularity μ p k r C hu T).2.2
  refine ⟨A, hA, fun s t hs hst x z => ?_⟩
  exact derivative_integral (fun v ↦ p v x z) r A s t hr hA.le hs hst
    (fun u hu0 => (SourceHeatHalfTimeDerivative.hasDerivAt_kernel_halfTime μ p k r C hu T
      u hu0 x z).differentiableAt)
    (SourceHeatHalfTimeDerivative.continuousOn_derivative_of_analytic μ p k r C hu T x z)
    (fun u hu0 => hbound u hu0 x z)

end BCCK.SourceHeatDerivativeIntegral
