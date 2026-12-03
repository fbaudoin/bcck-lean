module

public import Mathlib.MeasureTheory.Function.L2Space

/-! # The genuine square-integral bound for finite subprobabilities

Expansion of an actual nonnegative square, with genuine L²/L¹ integrability,
derives the scalar bound when total mass is at most one. No probability
normalization or target Jensen inequality is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.SubprobabilityL2
variable {X : Type*} [MeasurableSpace X]

theorem sq_integral_le (ν : Measure X) [IsFiniteMeasure ν]
    (hmass : ν univ ≤ 1) {f : X → ℝ} (hf : MemLp f 2 ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  have hi := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hs := hf.integrable_sq
  let c : ℝ := ∫ x, f x ∂ν
  have he : (∫ x, (f x - c) ^ 2 ∂ν) =
      (∫ x, f x ^ 2 ∂ν) - 2 * c * c + ν.real univ * c ^ 2 := by
    calc
      _ = ∫ x, (f x ^ 2 - (2 * c) * f x) + c ^ 2 ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x ↦ by ring)
      _ = (∫ x, f x ^ 2 - (2 * c) * f x ∂ν) + (∫ _x : X, c ^ 2 ∂ν) :=
        integral_add (hs.sub (hi.const_mul (2 * c))) (integrable_const _)
      _ = _ := by
        have he := integral_sub hs (hi.const_mul (2 * c))
        change (∫ x, f x ^ 2 - (2 * c) * f x ∂ν) = _ at he
        rw [he, integral_const_mul, integral_const]
        rfl
  have hv : 0 ≤ (∫ x, (f x - c) ^ 2 ∂ν) := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hm : ν.real univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hmass
  have hmc := mul_le_mul_of_nonneg_right hm (sq_nonneg c)
  rw [he] at hv
  dsimp only [c] at *
  nlinarith

end BCCK.SubprobabilityL2
