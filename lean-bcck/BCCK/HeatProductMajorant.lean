module
public import BCCK.SourceHeatKernelProperties
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Original Chapman–Kolmogorov majorant for composition sections -/

@[expose] public section
open MeasureTheory
namespace BCCK.HeatProductMajorant

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)

include heat in
/-- The original positive dilated kernels control the spatial product on the original measure. -/
theorem integrable_mul (s t A B : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hA : 0 ≤ A) (x y : X) (f g : X → ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z)
    (hf_le : ∀ z, f z ≤ A * p s z y) (hg_le : ∀ z, g z ≤ B * p t x z) :
    Integrable (fun z ↦ f z * g z) μ ∧
      (∫ z, f z * g z ∂μ) ≤ A * B * p (t+s) x y := by
  obtain ⟨hI,hEq⟩ := heat.chapman t ht s hs x y
  have bound : ∀ z, f z * g z ≤ (A*B)*(p t x z*p s z y) := fun z ↦ by
    calc
      _ ≤ (A*p s z y)*(B*p t x z) :=
        mul_le_mul (hf_le z) (hg_le z) (hg0 z) (mul_nonneg hA (heat.nonneg s hs z y))
      _ = _ := by ring
  have hM := hI.const_mul (A*B)
  have hfg : Integrable (fun z ↦ f z * g z) μ := hM.mono' (hf.mul hg)
    (Filter.Eventually.of_forall (fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 z) (hg0 z))]
      exact bound z))
  refine ⟨hfg,?_⟩
  calc
    _ ≤ ∫ z, (A*B)*(p t x z*p s z y) ∂μ :=
      integral_mono_ae hfg hM (Filter.Eventually.of_forall bound)
    _ = _ := by rw [integral_const_mul, hEq]
end BCCK.HeatProductMajorant
