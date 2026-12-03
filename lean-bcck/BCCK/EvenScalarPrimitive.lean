module

public import BCCK.NestedIntervalDyadicBlowupDerivative
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # An even scalar primitive from the positive half-line extends across zero -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000

namespace BCCK.EvenScalarPrimitive

local notation "ν" => (volume : Measure ℝ)

theorem deriv_odd {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x := by
  have h := deriv_comp_neg (f := f) (x := x)
  rw [show (fun r ↦ f (-r)) = f by funext r; exact he r] at h
  linarith

private theorem neg_restrict : MeasurePreserving (fun x : ℝ ↦ -x)
    ((ν).restrict (Iio 0)) ((ν).restrict (Ioi 0)) := by
  have h : MeasurePreserving (fun x : ℝ ↦ -x) ν ν :=
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving
  refine ⟨measurable_neg, ?_⟩
  rw [show (Iio (0:ℝ)) = (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 by ext x; exact neg_pos.symm,
    ← Measure.restrict_map measurable_neg measurableSet_Ioi, h.map_eq]

/-- The positive-half derivative of an even function gives a whole-line
square-integrable derivative and the same primitive identity on all intervals. -/
theorem extend_deriv {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x)
    (hpos : MemLp (deriv f) 2 ((ν).restrict (Ioi 0)))
    (hprimitive : ∀ x ≥ 0, f x = f 0 + ∫ r in 0..x, deriv f r) :
    MemLp (deriv f) 2 ν ∧
      (∀ x y : ℝ, f y - f x = ∫ r in x..y, deriv f r) ∧
      (∫ r, (deriv f r)^2) = 2 * ∫ r in Ioi (0:ℝ), (deriv f r)^2 := by
  have hn : MemLp (deriv f) 2 ((ν).restrict (Iio 0)) := by
    have hh : MemLp (fun x ↦ -deriv f (-x)) 2 ((ν).restrict (Iio 0)) :=
      (hpos.comp_measurePreserving neg_restrict).neg
    refine MemLp.ae_eq ?_ hh
    exact Eventually.of_forall fun x ↦ by
      change -deriv f (-x) = deriv f x
      rw [deriv_odd he, neg_neg]
  have hp : MemLp (deriv f) 2 ((ν).restrict (Ici 0)) := by
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have h : MemLp (deriv f) 2 ν := by
    rw [← Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_Ici (a := (0:ℝ))), compl_Ici]
    exact hp.add_measure hn
  have hprim (x : ℝ) : f x = f 0 + ∫ r in 0..x, deriv f r := by
    by_cases hx : 0 ≤ x
    · exact hprimitive x hx
    have hh := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := -x) (deriv f) (-1) 0
    simp only [zero_add, mul_zero, neg_mul, one_mul, neg_neg, smul_eq_mul, neg_mul, one_mul] at hh
    simp_rw [deriv_odd he] at hh
    rw [intervalIntegral.integral_neg, neg_neg] at hh
    rw [← hh, ← hprimitive (-x) (neg_nonneg.mpr (le_of_not_ge hx)), he]
  refine ⟨h, ?_, ?_⟩
  · intro x y
    have hi (a b : ℝ) : IntervalIntegrable (deriv f) ν a b :=
      intervalIntegrable_iff.mpr ((h.locallyIntegrable (by norm_num)).integrableOn_isCompact
        isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
    rw [hprim y, hprim x]
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
    linarith
  · let F : ℝ → ℝ := fun r ↦ (deriv f r)^2
    have heq := neg_restrict.integral_comp
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toMeasurableEquiv.measurableEmbedding F
    change (∫ r in Iio 0, F (-r)) = ∫ r in Ioi (0:ℝ), F r at heq
    simp_rw [show ∀ r, F (-r) = F r from fun r ↦ by simp [F, deriv_odd he]] at heq
    change (∫ r, F r) = 2 * ∫ r in Ioi (0:ℝ), F r
    have hs := integral_add_compl (measurableSet_Iio (a := (0:ℝ))) h.integrable_sq
    rw [compl_Iio] at hs
    change (∫ x in Iio (0:ℝ), F x) + (∫ x in Ici (0:ℝ), F x) = ∫ x, F x at hs
    rw [← hs, integral_Ici_eq_integral_Ioi, heq, two_mul]

end BCCK.EvenScalarPrimitive
