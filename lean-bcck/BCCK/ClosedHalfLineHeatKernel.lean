module
public import BCCK.ClosedHalfLineLebesgue
public import BCCK.EuclideanGaussianClosedForm

/-! # The folded Gaussian transition has its density on the actual half-line -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineHeatKernel

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineLebesgue
local notation "X" => HalfLine
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "q" => imageKernel
local notation "p" => EuclideanGaussianSource.sourceKernel 1

private theorem direct_continuous :
    Continuous (fun z : ℝ × (X × X) ↦ (z.1,(axis z.2.1,axis z.2.2))) :=
  continuous_fst.prodMk ((continuous_axis.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_snd))).prodMk (continuous_axis.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

private theorem reflected_continuous :
    Continuous (fun z : ℝ × (X × X) ↦ (z.1,(axis z.2.1,axis (-(z.2.2:ℝ))))) :=
  continuous_fst.prodMk ((continuous_axis.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_snd))).prodMk (continuous_axis.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).neg))

theorem measurable_kernel :
    Measurable (fun z : ℝ × (X × X) ↦ q z.1 z.2.1 z.2.2) :=
  ((EuclideanGaussianSource.properties 1).measurable.comp direct_continuous.measurable).add
    ((EuclideanGaussianSource.properties 1).measurable.comp reflected_continuous.measurable)

theorem nonneg_kernel (t : ℝ) (ht : 0 < t) (x y : X) : 0 ≤ q t x y :=
  ((EuclideanGaussianSource.properties 1).nonneg t ht _ _).trans
    (kernel_bound_by_direct t ht x y).1

theorem continuousOn_kernel :
    ContinuousOn (fun z : ℝ × (X × X) ↦ q z.1 z.2.1 z.2.2) {z | 0 < z.1} := by
  have hc := EuclideanGaussianClosedForm.continuousOn_sourceKernel 1
  exact (hc.comp direct_continuous.continuousOn (fun _ ht ↦ ht)).add
    (hc.comp reflected_continuous.continuousOn (fun _ ht ↦ ht))

theorem p_reflection (t : ℝ) (x y : Line) : p t (-x) (-y) = p t x y := by
  by_cases ht : 0 < t
  · simpa only [EuclideanGaussianSource.sourceKernel,PositiveTimeHeat.zeroExtend_of_pos _ ht]
      using kernel_neg t ht x y
  · simp only [EuclideanGaussianSource.sourceKernel,PositiveTimeHeat.zeroExtend,ite_eq_right ht]

theorem axis_neg (x : ℝ) : axis (-x) = -axis x := by
  ext i
  rfl

theorem symmetric_kernel (t : ℝ) (x y : X) : q t x y = q t y x := by
  unfold imageKernel
  rw [(EuclideanGaussianSource.properties 1).symmetric t (axis x) (axis y),
    axis_neg,axis_neg,(EuclideanGaussianSource.properties 1).symmetric t (axis x) (-axis y)]
  congr 1
  simpa only [neg_neg] using p_reflection t (axis y) (-axis x)

theorem uniform_upper (t : ℝ) (ht : 0 < t) (x y : X) :
    q t x y ≤ (2*EuclideanGaussianSemigroup.upperConstant 1)*t^(-(1:ℝ)/2) := by
  have h := (EuclideanGaussianSemigroup.uniform_upper 1) t ht (axis x) (axis y)
  have he := (kernel_bound_by_direct t ht x y).2.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  simpa only [mul_assoc,Nat.cast_one,neg_div] using he

theorem integrable_row (t : ℝ) (ht : 0 < t) (x : X) :
    Integrable (fun y ↦ q t x y) μ := by
  let f := fun y : Line ↦ p t (axis x) y
  let g := fun y : ℝ ↦ f (axis y)
  have hfg : Integrable f volume := by
    simpa only [f,EuclideanGaussianSource.sourceKernel,PositiveTimeHeat.zeroExtend_of_pos _ ht] using
      EuclideanGaussianHeat.integrable_row t (axis x)
  have hg : Integrable g volume :=
    axisIso.measurePreserving.integrable_comp_emb axisIso.toMeasurableEquiv.measurableEmbedding |>.mpr hfg
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hgn : Integrable (fun y : ℝ ↦ g (-y)) volume :=
    e.measurePreserving.integrable_comp_emb e.toMeasurableEquiv.measurableEmbedding |>.mpr hg
  exact measurePreserving.integrable_comp_emb embedding |>.mpr (hg.add hgn).integrableOn

/-- The actual folded transitions have the image density relative to the half-line measure. -/
theorem transition_density (t : ℝ≥0) (ht : 0 < t) (x : X) (A : Set X) (hA : MeasurableSet A) :
    (transition t x).real A = ∫ y in A, q t x y ∂μ := by
  have h : (transition t x).real A = (law x).real ((fun a : C(ℝ≥0, X) ↦ a t) ⁻¹' A) := by
    rw [← marginal x t,Measure.real,Measure.map_apply (continuous_eval_const t).measurable hA]
    rfl
  rw [h,image_density t ht x A hA]
  exact (integral_image (fun y ↦ p t (axis x) (axis y)+p t (axis x) (axis (-y))) A hA).symm

theorem mass_kernel (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ y, q t x y ∂μ) = 1 := by
  have h := (transition_density t.toNNReal (Real.toNNReal_pos.mpr ht) x univ MeasurableSet.univ).symm
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,Measure.restrict_univ,
    Real.coe_toNNReal t ht.le] using h

theorem measurable_row (t : ℝ) (x : X) : Measurable (q t x) :=
  measurable_kernel.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem row_eq (t : ℝ≥0) (ht : 0 < t) (x : X) :
    transition t x = (μ).withDensity (fun y ↦ ENNReal.ofReal (q t x y)) := by
  ext A hA
  rw [withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_row t ht x).integrableOn)
      (Eventually.of_forall (nonneg_kernel t ht x)), ← transition_density t ht x A hA,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Half-line transition averages are the literal integrals of the original image density. -/
theorem integral_transition (t : ℝ≥0) (ht : 0 < t) (x : X) (f : X → ℝ) :
    (∫ y, f y ∂transition t x) = ∫ y, q t x y * f y ∂μ := by
  rw [row_eq t ht x, integral_withDensity_eq_integral_toReal_smul
    (measurable_row t x).ennreal_ofReal (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (nonneg_kernel t ht x _),smul_eq_mul]

end BCCK.ClosedHalfLineHeatKernel
