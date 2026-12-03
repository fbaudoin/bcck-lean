module
public import PAM.L2Pairing
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Multiplication by bounded real weights in the original L² space -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace BCCK.BoundedRealL2Multiplier

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (a : X → ℝ) (ha : Measurable a) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, |a x| ≤ C)
local notation "H" => Lp ℝ (2:ℝ≥0∞) μ

include ha hC hbound in
theorem memLp (f : H) : MemLp (fun x ↦ a x * f x) 2 μ := by
  apply ((Lp.memLp f).const_smul C).mono
  · exact ha.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    change ‖a x*f x‖ ≤ ‖C*f x‖
    rw [norm_mul,norm_mul,Real.norm_eq_abs (a x),Real.norm_eq_abs C,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

include ha hC hbound in
def value (f : H) : H := (memLp μ a ha C hC hbound f).toLp (fun x ↦ a x*f x)

theorem value_ae (f : H) : (value μ a ha C hC hbound f : X → ℝ) =ᵐ[μ] fun x ↦ a x*f x :=
  MemLp.coeFn_toLp _

theorem norm_value_le (f : H) : ‖value μ a ha C hC hbound f‖ ≤ C * ‖f‖ := by
  have h : ‖value μ a ha C hC hbound f‖ ≤ ‖C • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [value_ae μ a ha C hC hbound f,Lp.coeFn_smul C f] with x hx hy
    change (C • f : H) x = C*f x at hy
    rw [hx,hy,norm_mul,norm_mul,Real.norm_eq_abs (a x),Real.norm_eq_abs C,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] at h

/-- Literal bounded multiplication acts linearly on actual L² classes. -/
def operator : H →L[ℝ] H :=
  (show H →ₗ[ℝ] H from
    { toFun := value μ a ha C hC hbound
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [value_ae μ a ha C hC hbound (f+g),value_ae μ a ha C hC hbound f,
          value_ae μ a ha C hC hbound g,Lp.coeFn_add f g,
          Lp.coeFn_add (value μ a ha C hC hbound f) (value μ a ha C hC hbound g)]
          with x hfg hf hg hsum hsum'
        rw [hfg,hsum,hsum']
        simp only [Pi.add_apply,hf,hg,mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [value_ae μ a ha C hC hbound (c • f),value_ae μ a ha C hC hbound f,
          Lp.coeFn_smul c f,Lp.coeFn_smul c (value μ a ha C hC hbound f)] with x hcf hf hc hc'
        rw [RingHom.id_apply,hcf,hc,hc',Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul]
        ring }).mkContinuous C (norm_value_le μ a ha C hC hbound)

theorem operator_ae (f : H) :
    (operator μ a ha C hC hbound f : X → ℝ) =ᵐ[μ] fun x ↦ a x*f x :=
  value_ae μ a ha C hC hbound f

theorem symmetric (f g : H) :
    inner ℝ (operator μ a ha C hC hbound f) g =
      inner ℝ f (operator μ a ha C hC hbound g) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul,PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [operator_ae μ a ha C hC hbound f,operator_ae μ a ha C hC hbound g]
    with x hf hg
  rw [hf,hg]
  ring

theorem norm_on_support (f : H) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, f x ≠ 0 → |a x| ≤ c) :
    ‖operator μ a ha C hC hbound f‖ ≤ c * ‖f‖ := by
  have he : ‖operator μ a ha C hC hbound f‖ ≤ ‖c • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [operator_ae μ a ha C hC hbound f,Lp.coeFn_smul c f,h] with x hAx hcx hx
    change (c • f : H) x = c*f x at hcx
    rw [hAx,hcx,norm_mul,norm_mul,Real.norm_eq_abs (a x),Real.norm_eq_abs c,abs_of_nonneg hc]
    by_cases hf : f x = 0
    · rw [hf,norm_zero,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (hx hf) (norm_nonneg _)
  rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at he

end BCCK.BoundedRealL2Multiplier
