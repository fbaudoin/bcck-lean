module
public import BCCK.ScaledMeasureL2

/-! # Spatial changes of variables for the actual diffusion integral -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.MeasuredHeatDilation
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : X ≃ᵐ X)
  (b : ℝ) (hb : 0 < b) (hm : μ = ENNReal.ofReal b • μ.map S)

include hm in
/-- The inverse substitution yields the exact scaled original measure. -/
theorem inverse_map : Measure.map S.symm μ = ENNReal.ofReal b • μ := by
  have h := congrArg (Measure.map S.symm) hm
  rw [Measure.map_smul (hf := S.symm.measurable.aemeasurable),
    Measure.map_map S.symm.measurable S.measurable] at h
  simpa only [S.symm_comp_self, Measure.map_id] using h

include hb hm in
/-- Actual degree-zero heat action transports the original signed initial profile. -/
theorem integral_eq (p : ℝ → X → X → ℝ) {a t : ℝ} (ht : 0 < t)
    (hscale : ∀ s > 0, ∀ x y, p (a*s) (S x) (S y) = b⁻¹ * p s x y)
    (f : X → ℝ) (x : X) :
    (∫ y, p (a*t) (S x) y * f y ∂μ) = ∫ y, p t x y * f (S y) ∂μ := by
  let F := fun y ↦ p (a*t) (S x) y * f y
  change (∫ y, F y ∂μ) = _
  calc
    _ = ∫ y, F y ∂(ENNReal.ofReal b • μ.map S) := congrArg (fun m ↦ ∫ y, F y ∂m) hm
    _ = b * ∫ y, F (S y) ∂μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hb.le, smul_eq_mul, integral_map_equiv]
    _ = _ := by
      change b * (∫ y, p (a*t) (S x) (S y) * f (S y) ∂μ) = _
      simp_rw [hscale t ht x, mul_assoc, integral_const_mul, ← mul_assoc,
        mul_inv_cancel₀ hb.ne', one_mul]

end BCCK.MeasuredHeatDilation
