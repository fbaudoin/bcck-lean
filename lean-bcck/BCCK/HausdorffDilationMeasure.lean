module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Map

/-! # Exact Hausdorff measure scaling under a measurable metric dilation -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

namespace BCCK.HausdorffDilationMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (S : X ≃ᵐ X) (b : ℝ) (hb : 0 < b) (hS : ∀ x y, dist (S x) (S y) = b * dist x y)
  (d : ℝ) (hd : 0 ≤ d)

include hb hS hd in
/-- The actual Hausdorff measure of every set has the exact dilation factor. -/
theorem image (A : Set X) :
    μH[d] (S '' A) = (ENNReal.ofReal b)^d * μH[d] A := by
  have hf : LipschitzWith b.toNNReal S := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal b hb.le, hS]
  have hB : LipschitzWith b⁻¹.toNNReal S.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hS (S.symm x) (S.symm y)
    rw [S.apply_symm_apply, S.apply_symm_apply] at h
    rw [Real.coe_toNNReal b⁻¹ (inv_nonneg.mpr hb.le), h, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  apply (hf.hausdorffMeasure_image_le hd A).antisymm
  have h := hB.hausdorffMeasure_image_le hd (S '' A)
  rw [show S.symm '' (S '' A) = A from S.toEquiv.symm_image_image A] at h
  have h' : (ENNReal.ofReal b)^d * μH[d] A ≤
      (ENNReal.ofReal b)^d * ((ENNReal.ofReal b⁻¹)^d * μH[d] (S '' A)) :=
    mul_le_mul' le_rfl h
  have he : (ENNReal.ofReal b)^d*(ENNReal.ofReal b⁻¹)^d = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hd, ← ENNReal.ofReal_mul hb.le,
      mul_inv_cancel₀ hb.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
  rwa [← mul_assoc, he, one_mul] at h'

include hb hS hd in
/-- Scalar normalization preserves the exact scaled pushforward identity on the original space. -/
theorem map (c : ℝ≥0∞) :
    c • μH[d] = (ENNReal.ofReal b)^d • (c • μH[d]).map S := by
  ext A hA
  rw [smul_apply, smul_apply, S.map_apply, smul_apply]
  have h := image S b hb hS d hd (S ⁻¹' A)
  have he : S '' (S ⁻¹' A) = A := S.surjective.image_preimage A
  rw [he] at h
  rw [h]
  simp only [smul_eq_mul, mul_left_comm c]

end BCCK.HausdorffDilationMeasure
