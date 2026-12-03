module
public import BCCK.EuclideanGaussianFourierKernel
public import BCCK.EuclideanGaussianSemigroup
public import Mathlib.Analysis.Fourier.Convolution

/-! # Fourier identity for the actual Gaussian semigroup on integrable tests -/

@[expose] public section

open MeasureTheory Set Complex
open scoped ENNReal NNReal FourierTransform Convolution
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianHeat

/-- The complex extension of the literal positive-time heat integral. -/
def kernelAction {n : ℕ} (t : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, (kernel t x y : ℂ) * f y

private theorem kernel_translate {n : ℕ} (t : ℝ) (ht : 0 < t) (x y : Space n) :
    kernel t x y = kernel t 0 (x-y) := by
  rw [kernel_formula t ht x y, kernel_formula t ht 0 (x-y), dist_eq_norm, dist_eq_norm]
  simp only [zero_sub, norm_neg]

private theorem kernelAction_eq_convolution {n : ℕ} (t : ℝ) (ht : 0 < t) (f : Space n → ℂ) :
    kernelAction t f = f ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun y ↦ (kernel t 0 y : ℂ)) := by
  funext x
  rw [kernelAction, convolution_def]
  apply integral_congr_ae
  filter_upwards [] with y
  change (kernel t x y : ℂ) * f y = f y * (kernel t 0 (x-y) : ℂ)
  rw [kernel_translate t ht x y, mul_comm]

theorem integrable_kernelAction {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : Space n → ℂ) (hf : Integrable f) : Integrable (kernelAction t f) := by
  rw [kernelAction_eq_convolution t ht]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (integrable_row t 0).ofReal

/-- The actual complex heat integral has the exact Fourier multiplier
on integrable input functions. -/
theorem fourier_kernelAction {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : Space n → ℂ) (hf : Integrable f) (ξ : Space n) :
    𝓕 (kernelAction t f) ξ = heatMultiplier t ξ * 𝓕 f ξ := by
  rw [kernelAction_eq_convolution t ht]
  have hc : Integrable (fun y : Space n ↦ (kernel t 0 y : ℂ)) := (integrable_row t 0).ofReal
  calc
    _ = 𝓕 f ξ * 𝓕 (fun y : Space n ↦ (kernel t 0 y : ℂ)) ξ :=
      Real.fourier_mul_convolution_eq hf hc ξ
    _ = _ := by rw [fourier_origin t ht, mul_comm]

/-- The actual original real Gaussian semigroup agrees with the integral
acting on the complex-valued lift of every original L² class. -/
theorem kernelAction_ofReal_ae {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (Space n))) :
    (fun x ↦ (((EuclideanGaussianSemigroup.semigroup n).operator t f) x : ℂ)) =ᵐ[volume]
      kernelAction t (fun y ↦ (f y : ℂ)) := by
  have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
  filter_upwards [(EuclideanGaussianSemigroup.semigroup n).kernel t ht f] with x hx
  have h : (EuclideanGaussianSemigroup.semigroup n).operator t f x =
      ∫ y, kernel t x y * f y := by
    simpa only [EuclideanGaussianSource.sourceKernel,
      PositiveTimeHeat.zeroExtend_of_pos _ ht'] using hx
  rw [h, kernelAction, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

/-- The original Gaussian operator has the exact Fourier symbol on the
dense integrable real L² test class, with pointwise equality in frequency. -/
theorem fourier_original {n : ℕ} (t : ℝ≥0) (ht : 0 < t)
    (f : Lp ℝ 2 (volume : Measure (Space n))) (hf : Integrable (fun y ↦ f y))
    (ξ : Space n) :
    𝓕 (fun x ↦ (((EuclideanGaussianSemigroup.semigroup n).operator t f) x : ℂ)) ξ =
      heatMultiplier t ξ * 𝓕 (fun x ↦ (f x : ℂ)) ξ := by
  rw [Real.fourier_congr_ae (kernelAction_ofReal_ae t ht f)]
  exact fourier_kernelAction t (NNReal.coe_pos.mpr ht) (fun y ↦ (f y : ℂ)) hf.ofReal ξ

end BCCK.EuclideanGaussianHeat
