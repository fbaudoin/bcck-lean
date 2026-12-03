module

public import BCCK.HeatKernelPointwise
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Continuous kernels are determined by their finite ball-rectangle integrals

This local argument does not assume prior kernel symmetry, CK, or a finite
total spatial measure. Finite positive balls are the actual Ahlfors consequences
needed here. It is intended to transport actual operator symmetry to kernels.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

namespace BCCK.ContinuousRectangleUniqueness

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ]
  [Measure.IsOpenPosMeasure μ]
  (hfin : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.ball x r) < ∞)

include hfin
/-- Vanishing finite ball-rectangle averages exclude a positive value of a continuous function. -/
theorem nonpos (D : X × X → ℝ) (hD : Continuous D) (C : ℝ)
    (hbound : ∀ q, ‖D q‖ ≤ C)
    (hzero : ∀ x y : X, ∀ r s : ℝ, 0 < r → 0 < s →
      (∫ q in Metric.ball x r ×ˢ Metric.ball y s, D q ∂μ.prod μ) = 0) :
    ∀ q, D q ≤ 0 := by
  intro q
  by_contra hnot
  have hpos : 0 < D q := lt_of_not_ge hnot
  have hn : {z | D q / 2 < D z} ∈ 𝓝 q :=
    (hD.continuousAt.eventually (eventually_gt_nhds (by linarith : D q / 2 < D q)))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.mp hV
  let A := Metric.ball q.1 r ×ˢ Metric.ball q.2 s
  have hA : MeasurableSet A := measurableSet_ball.prod measurableSet_ball
  have hAf : (μ.prod μ) A < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (hfin q.1 r hr) (hfin q.2 s hs)
  have hAp : 0 < (μ.prod μ) A := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos
      (Metric.isOpen_ball.measure_pos μ ⟨q.1, Metric.mem_ball_self hr⟩).ne'
      (Metric.isOpen_ball.measure_pos μ ⟨q.2, Metric.mem_ball_self hs⟩).ne'
  have : IsFiniteMeasure ((μ.prod μ).restrict A) := isFiniteMeasure_restrict.mpr hAf.ne
  have hi : IntegrableOn D A (μ.prod μ) :=
    ⟨hD.aestronglyMeasurable.restrict,
      HasFiniteIntegral.of_bounded (Eventually.of_forall hbound)⟩
  have hc : IntegrableOn (fun _ : X × X ↦ D q / 2) A (μ.prod μ) :=
    integrableOn_const hAf.ne
  have hle : D q / 2 * (μ.prod μ).real A ≤ ∫ z in A, D z ∂μ.prod μ := by
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using
      setIntegral_mono_on hc hi hA (fun z hz ↦
        (hUV ⟨hrU hz.1, hsV hz.2⟩).le)
  have hstrict : 0 < D q / 2 * (μ.prod μ).real A :=
    mul_pos (half_pos hpos) (ENNReal.toReal_pos hAp.ne' hAf.ne)
  rw [hzero q.1 q.2 r s hr hs] at hle
  exact (not_lt_of_ge hle) hstrict

/-- Zero rectangle averages determine a bounded continuous function pointwise. -/
theorem eq_zero (D : X × X → ℝ) (hD : Continuous D) (C : ℝ)
    (hbound : ∀ q, ‖D q‖ ≤ C)
    (hzero : ∀ x y : X, ∀ r s : ℝ, 0 < r → 0 < s →
      (∫ q in Metric.ball x r ×ˢ Metric.ball y s, D q ∂μ.prod μ) = 0) :
    ∀ q, D q = 0 := by
  have hle := nonpos μ hfin D hD C hbound hzero
  have hge := nonpos μ hfin (fun q ↦ -D q) hD.neg C
    (fun q ↦ by simpa only [norm_neg] using hbound q)
    (fun x y r s hr hs ↦ by rw [integral_neg, hzero x y r s hr hs, neg_zero])
  intro q
  exact le_antisymm (hle q) (neg_nonpos.mp (hge q))

omit [Measure.IsOpenPosMeasure μ] in
/-- Finite ball products and a genuine bound supply all required local real integrability. -/
theorem integrableOn_ball_product (D : X × X → ℝ) (hD : Continuous D) (C : ℝ)
    (hbound : ∀ q, ‖D q‖ ≤ C) (x y : X) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn D (Metric.ball x r ×ˢ Metric.ball y s) (μ.prod μ) := by
  have hAf : (μ.prod μ) (Metric.ball x r ×ˢ Metric.ball y s) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (hfin x r hr) (hfin y s hs)
  have : IsFiniteMeasure ((μ.prod μ).restrict (Metric.ball x r ×ˢ Metric.ball y s)) :=
    isFiniteMeasure_restrict.mpr hAf.ne
  exact ⟨hD.aestronglyMeasurable.restrict,
    HasFiniteIntegral.of_bounded (Eventually.of_forall hbound)⟩

/-- Equality of all finite ball-rectangle averages determines bounded continuous kernels. -/
theorem eq_of_integrals (D E : X × X → ℝ) (hD : Continuous D) (hE : Continuous E)
    (C F : ℝ) (hDb : ∀ q, ‖D q‖ ≤ C) (hEb : ∀ q, ‖E q‖ ≤ F)
    (hav : ∀ x y : X, ∀ r s : ℝ, 0 < r → 0 < s →
      (∫ q in Metric.ball x r ×ˢ Metric.ball y s, D q ∂μ.prod μ) =
        ∫ q in Metric.ball x r ×ˢ Metric.ball y s, E q ∂μ.prod μ) : D = E := by
  have hz := eq_zero μ hfin (fun q ↦ D q - E q) (hD.sub hE) (C + F)
    (fun q ↦ (norm_sub_le _ _).trans (add_le_add (hDb q) (hEb q)))
    (fun x y r s hr hs ↦ by
      rw [integral_sub (integrableOn_ball_product μ hfin D hD C hDb x y r s hr hs)
        (integrableOn_ball_product μ hfin E hE F hEb x y r s hr hs),
        hav x y r s hr hs, sub_self])
  exact funext (fun q ↦ sub_eq_zero.mp (hz q))

end BCCK.ContinuousRectangleUniqueness
