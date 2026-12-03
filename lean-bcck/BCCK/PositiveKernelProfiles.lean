module
public import BCCK.NonnegativeKernelOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Original nonnegative kernel averages preserve order and sums of profiles -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.PositiveKernelProfiles

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K)

local notation "U" => NonnegativeKernelOperator.apply μ K

omit [MeasurableSpace Ω] in
/-- Order of the initial spatial classes gives exact pointwise order of the averages. -/
theorem mono (f g : X → ℝ≥0∞) (h : f ≤ᵐ[μ] g) (x : X) (ω : Ω) :
    U f (x,ω) ≤ U g (x,ω) := by
  apply lintegral_mono_ae
  exact h.mono (fun y hy ↦ mul_le_mul' le_rfl hy)

include hK in
/-- Scaling the original nonnegative profile scales the actual average, including infinite ones. -/
theorem scale (b : ℝ≥0∞) (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) (ω : Ω) :
    U (fun y ↦ b*f y) (x,ω) = b*U f (x,ω) := by
  have hrow : Measurable (fun y ↦ K ((x,y),ω)) := hK.comp (by fun_prop)
  change (∫⁻ y, K ((x,y),ω)*(b*f y) ∂μ) = b * ∫⁻ y, K ((x,y),ω)*f y ∂μ
  have hmf : Measurable (fun y ↦ K ((x,y),ω)*f y) := hrow.mul hf
  calc
    _ = ∫⁻ y, b*(K ((x,y),ω)*f y) ∂μ := by
      apply lintegral_congr
      intro y
      ac_rfl
    _ = _ := lintegral_const_mul b hmf

include hK in
/-- The literal extended nonnegative average is additive on measurable profiles. -/
theorem add (f g : X → ℝ≥0∞) (hf : Measurable f) (x : X) (ω : Ω) :
    U (fun y ↦ f y+g y) (x,ω) = U f (x,ω)+U g (x,ω) := by
  have hrow : Measurable (fun y ↦ K ((x,y),ω)) := hK.comp (by fun_prop)
  change (∫⁻ y, K ((x,y),ω)*(f y+g y) ∂μ) = _
  simp_rw [mul_add]
  exact lintegral_add_left (hrow.mul hf) _

/-- A common power constant suffices for splitting a spatial moment into two contributions. -/
theorem pow_add_le (x y : ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q) :
    (x+y)^q ≤ (2:ℝ≥0∞)^q*(x^q+y^q) := by
  have h : x+y ≤ 2*max x y := by
    rw [two_mul]
    exact add_le_add (le_max_left x y) (le_max_right x y)
  refine (ENNReal.rpow_le_rpow h hq).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq]
  apply mul_le_mul' le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    simpa only [zero_add] using add_le_add (zero_le : 0 ≤ x^q) (le_refl (y^q))
  · rw [max_eq_left h]
    simpa only [add_zero] using add_le_add (le_refl (x^q)) (zero_le : 0 ≤ y^q)

end BCCK.PositiveKernelProfiles
