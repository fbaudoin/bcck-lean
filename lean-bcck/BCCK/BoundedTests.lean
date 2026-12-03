module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Tactic.Linarith

/-! # Bounded integrable tests in the white-noise space

BCCK uses `L¹ ∩ L∞ ⊆ L²` in the proof of its Riesz-kernel representation
and sets `Λ₀ = L²` in `def:Sobolev-space`. The underlying measure may be infinite.
This inclusion does not assert positive-order covariance admissibility.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace BCCK.BoundedTests

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- Integrability and an almost-everywhere bound imply genuine square integrability. -/
theorem integrable_sq_of_bound (hf : Integrable f μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable (fun x ↦ f x ^ 2) μ := by
  apply (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.pow 2)
  filter_upwards [hC] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  change f x ^ 2 ≤ C * |f x|
  nlinarith [abs_nonneg (f x), sq_abs (f x)]

/-- BCCK's bounded integrable tests belong to the separate white-noise spatial space. -/
theorem memLp_two (hf : Integrable f μ) (hb : MemLp f ∞ μ) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
  apply integrable_sq_of_bound hf (lpNorm f ∞ μ)
  simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hb

end BCCK.BoundedTests
