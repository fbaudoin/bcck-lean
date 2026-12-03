module
public import BCCK.BilinearSectionSeries
public import BCCK.HeatProductMajorant
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # The common scalar bound for the white and colored composition norm sums -/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.CompositionCoefficientMajorant

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)

include heat in
/-- Positive coefficient norm sums with a common heat profile bound give an integrable
product and its actual summed spatial integrals. -/
theorem integrate (σ A R s t : ℝ) (hσ : 0 < σ) (hA : 0 ≤ A) (hs : 0 < s) (ht : 0 < t)
    (x y : X) (early late : ℕ → X → ℝ)
    (me : ∀ i, Measurable (early i)) (ml : ∀ j, Measurable (late j))
    (he0 : ∀ n z, 0 ≤ early n z) (hl0 : ∀ n z, 0 ≤ late n z)
    (he : ∀ z, Summable (fun n ↦ early n z) ∧
      (∑' n, early n z) ≤ (A * Real.exp (R * s)) * p (σ * s) z y)
    (hl : ∀ z, Summable (fun n ↦ late n z) ∧
      (∑' n, late n z) ≤ (A * Real.exp (R * t)) * p (σ * t) x z) :
    Integrable (fun z ↦ (∑' n, early n z) * (∑' n, late n z)) μ ∧
    HasSum (fun ij : ℕ × ℕ ↦ ∫ z, late ij.1 z * early ij.2 z ∂μ)
      (∫ z, (∑' n, early n z) * (∑' n, late n z) ∂μ) ∧
    (∑' ij : ℕ × ℕ, ∫ z, late ij.1 z * early ij.2 z ∂μ) ≤
      A ^ 2 * Real.exp (R * (s + t)) * p (σ * (s + t)) x y := by
  obtain ⟨hint, hle⟩ := HeatProductMajorant.integrable_mul μ p heat (σ * s) (σ * t)
    (A * Real.exp (R * s)) (A * Real.exp (R * t)) (mul_pos hσ hs) (mul_pos hσ ht)
    (mul_nonneg hA (Real.exp_pos _).le) x y _ _
    (Measurable.tsum me).aestronglyMeasurable (Measurable.tsum ml).aestronglyMeasurable
    (fun z ↦ tsum_nonneg (fun n ↦ he0 n z)) (fun z ↦ tsum_nonneg (fun n ↦ hl0 n z))
    (fun z ↦ (he z).2) (fun z ↦ (hl z).2)
  have norms_early (n z) : ‖early n z‖ = early n z := Real.norm_of_nonneg (he0 n z)
  have norms_late (n z) : ‖late n z‖ = late n z := Real.norm_of_nonneg (hl0 n z)
  have hsum : HasSum (fun ij : ℕ × ℕ ↦ ∫ z, late ij.1 z * early ij.2 z ∂μ)
      (∫ z, (∑' n, early n z) * (∑' n, late n z) ∂μ) := by
    simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
      BilinearSectionSeries.hasSum_integral_product μ (ContinuousLinearMap.mul ℝ ℝ) late early
        (fun z ↦ ∑' n, late n z) (fun z ↦ ∑' n, early n z)
        (fun z ↦ (hl z).1.hasSum) (fun z ↦ (he z).1.hasSum)
        (fun z ↦ by simpa only [norms_late] using (hl z).1)
        (fun z ↦ by simpa only [norms_early] using (he z).1)
        (fun n ↦ (ml n).aestronglyMeasurable) (fun n ↦ (me n).aestronglyMeasurable)
        (by simpa only [norms_late, norms_early, mul_comm] using hint)
  refine ⟨hint, hsum, hsum.tsum_eq.le.trans (hle.trans_eq ?_)⟩
  rw [show σ * t + σ * s = σ * (s + t) by ring,
    show R * (s + t) = R * s + R * t by ring, Real.exp_add]
  ring

end BCCK.CompositionCoefficientMajorant
