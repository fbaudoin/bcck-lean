module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolutely integrable spatial series on arbitrary index types

A summable nonnegative spatial weight and an integrable time envelope justify
absolute integrability and the spatial/time exchange. Countability is derived
from the weight's support; the whole spatial index type need not be countable.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace PAM.DominatedSpatialSeries

variable {ι X : Type*} [MeasurableSpace X] {ν : Measure X}

omit [MeasurableSpace X] in
/-- Pointwise domination gives unconditional absolute spatial convergence. -/
theorem summable_norm (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hw : Summable w) (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) (x : X) :
    Summable (fun i ↦ ‖F i x‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hbound i x) (hw.mul_right _)

/-- Each term is genuinely integrable, before any exchange is performed. -/
theorem integrable_term (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hm : ∀ i, AEStronglyMeasurable (F i) ν) (hi : Integrable h ν)
    (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) (i : ι) : Integrable (F i) ν :=
  (hi.const_mul (w i)).mono' (hm i) (Filter.Eventually.of_forall (hbound i))

/-- The time integrals of absolute spatial terms form a summable family. -/
theorem summable_integral_norm (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hw : Summable w) (hm : ∀ i, AEStronglyMeasurable (F i) ν) (hi : Integrable h ν)
    (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) :
    Summable (fun i ↦ ∫ x, ‖F i x‖ ∂ν) := by
  apply Summable.of_nonneg_of_le (fun i ↦ integral_nonneg (fun x ↦ norm_nonneg _))
    (f := fun i ↦ w i * ∫ x, h x ∂ν)
  · intro i
    rw [← integral_const_mul]
    exact integral_mono (integrable_term F w h hm hi hbound i).norm
      (hi.const_mul _) (hbound i)
  · exact hw.mul_right _

omit [MeasurableSpace X] in
/-- Outside the countable weight support, every time section vanishes. -/
theorem eq_zero_of_weight_eq_zero (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) (i : ι) (hi : w i = 0) (x : X) :
    F i x = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [hi, zero_mul] using hbound i x) (norm_nonneg _)

/-- Absolute spatial summation is integrable on the original time measure. -/
theorem integrable_sum_norm (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hw : Summable w) (hm : ∀ i, AEStronglyMeasurable (F i) ν) (hi : Integrable h ν)
    (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) :
    Integrable (fun x ↦ ∑' i, ‖F i x‖) ν := by
  let S := Function.support w
  have : Countable S := hw.countable_support.to_subtype
  have he (x : X) : (∑' i : S, ‖F i x‖) = ∑' i, ‖F i x‖ := by
    apply tsum_subtype_eq_of_support_subset (f := fun i ↦ ‖F i x‖) (s := S)
    intro i hi
    by_contra hn
    exact hi (by simp [eq_zero_of_weight_eq_zero F w h hbound i (not_ne_iff.mp hn) x])
  apply (hi.const_mul (∑' i, w i)).mono'
  · simpa only [he] using (AEStronglyMeasurable.tsum
      (L := SummationFilter.unconditional S) (fun i : S ↦ (hm i).norm))
  · exact Filter.Eventually.of_forall (fun x ↦ by
      rw [Real.norm_of_nonneg (tsum_nonneg (fun i ↦ norm_nonneg _)), ← tsum_mul_right]
      exact Summable.tsum_le_tsum (fun i ↦ hbound i x)
        (summable_norm F w h hw hbound x) (hw.mul_right _))

/-- The signed sum is integrable because its absolute spatial sum is integrable. -/
theorem integrable_sum (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hw : Summable w) (hm : ∀ i, AEStronglyMeasurable (F i) ν) (hi : Integrable h ν)
    (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) :
    Integrable (fun x ↦ ∑' i, F i x) ν := by
  let S := Function.support w
  have : Countable S := hw.countable_support.to_subtype
  have he (x : X) : (∑' i : S, F i x) = ∑' i, F i x := by
    apply tsum_subtype_eq_of_support_subset (f := fun i ↦ F i x) (s := S)
    intro i hi
    by_contra hn
    exact hi (eq_zero_of_weight_eq_zero F w h hbound i (not_ne_iff.mp hn) x)
  apply (integrable_sum_norm F w h hw hm hi hbound).mono'
  · simpa only [he] using (AEStronglyMeasurable.tsum
      (L := SummationFilter.unconditional S) (fun i : S ↦ hm i))
  · exact Filter.Eventually.of_forall (fun x ↦
      norm_tsum_le_tsum_norm (summable_norm F w h hw hbound x))

/-- Unconditional spatial summation commutes with time integration. -/
theorem integral_sum (F : ι → X → ℝ) (w : ι → ℝ) (h : X → ℝ)
    (hw : Summable w) (hm : ∀ i, AEStronglyMeasurable (F i) ν) (hi : Integrable h ν)
    (hbound : ∀ i x, ‖F i x‖ ≤ w i * h x) :
    (∫ x, ∑' i, F i x ∂ν) = ∑' i, ∫ x, F i x ∂ν := by
  let S := Function.support w
  have : Countable S := hw.countable_support.to_subtype
  have hz (i : ι) (hn : i ∉ S) (x : X) : F i x = 0 :=
    eq_zero_of_weight_eq_zero F w h hbound i (not_ne_iff.mp hn) x
  have he (x : X) : (∑' i : S, F i x) = ∑' i, F i x := by
    apply tsum_subtype_eq_of_support_subset (f := fun i ↦ F i x) (s := S)
    intro i hi
    by_contra hn
    exact hi (hz i hn x)
  have hint : Function.support (fun i ↦ ∫ x, F i x ∂ν) ⊆ S := by
    intro i hi
    by_contra hn
    exact hi (by simp only [hz i hn, integral_zero])
  rw [← tsum_subtype_eq_of_support_subset hint,
    integral_tsum_of_summable_integral_norm
      (fun i : S ↦ integrable_term F w h hm hi hbound i)
      ((summable_integral_norm F w h hw hm hi hbound).subtype (fun i ↦ i ∈ S))]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ (he x).symm))

end PAM.DominatedSpatialSeries
