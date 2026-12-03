module
public import BCCK.ClosedHalfLineHeatKernel

/-! # The Chapman–Kolmogorov identity for the original reflected Gaussian rows -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineHeatKernel

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity ClosedHalfLineLebesgue
local notation "X" => HalfLine
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "q" => imageKernel
local notation "p" => EuclideanGaussianSource.sourceKernel 1

theorem kernel_fold_first (t : ℝ) (z : Line) (y : X) :
    q t (fold z) y = p t z (axis y) + p t z (-(axis y)) := by
  unfold imageKernel
  rw [axis_neg]
  rcases axis_fold_eq z with hz | hz
  · rw [hz]
  · rw [hz]
    have h₁ := p_reflection t z (-(axis y))
    have h₂ := p_reflection t z (axis y)
    rw [neg_neg] at h₁
    rw [h₁,h₂,add_comm]

private theorem integral_line_transition (t : ℝ≥0) (ht : 0 < t) (x : Line) (f : Line → ℝ) :
    (∫ y, f y ∂EuclideanGaussianPath.transition 1 t x) = ∫ y, p t x y * f y := by
  have hrow : Measurable (p t x) :=
    (EuclideanGaussianSource.properties 1).measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [EuclideanGaussianPath.transition, HeatProbabilityTransition.transition_pos _ _ _ t ht x]
  change (∫ y, f y ∂(volume : Measure Line).withDensity (fun z ↦ ENNReal.ofReal (p t x z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hrow.ennreal_ofReal
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal ((EuclideanGaussianSource.properties 1).nonneg t ht x _),smul_eq_mul]

theorem chapman (s : ℝ) (hs : 0 < s) (t : ℝ) (ht : 0 < t) (x y : X) :
    Integrable (fun z ↦ q s x z * q t z y) μ ∧
      (∫ z, q s x z * q t z y ∂μ) = q (s+t) x y := by
  have hm : Measurable (fun z ↦ q t z y) := by
    simp_rw [← symmetric_kernel t y]
    exact measurable_row t y
  constructor
  · rw [show (fun z ↦ q s x z * q t z y) = (fun z ↦ q t z y * q s x z) from
      funext fun _ ↦ mul_comm _ _]
    apply (integrable_row s hs x).bdd_mul hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg_kernel t ht z y)]
    exact uniform_upper t ht z y
  · let sn := s.toNNReal
    have hsn : 0 < sn := Real.toNNReal_pos.mpr hs
    have hsn' : (sn : ℝ) = s := Real.coe_toNNReal s hs.le
    have he := integral_transition sn hsn x (fun z ↦ q t z y)
    rw [hsn'] at he
    rw [← he,transition_apply,
      integral_map continuous_fold.measurable.aemeasurable hm.aestronglyMeasurable,
      integral_line_transition sn hsn,hsn']
    simp_rw [kernel_fold_first, mul_add]
    have h₁ := (EuclideanGaussianSource.properties 1).chapman s hs t ht (axis x) (axis y)
    have h₂ := (EuclideanGaussianSource.properties 1).chapman s hs t ht (axis x) (-(axis y))
    rw [integral_add h₁.1 h₂.1,h₁.2,h₂.2,imageKernel,axis_neg]

theorem properties : SourceHeatKernelProperties.Properties μ q where
  measurable := measurable_kernel
  nonneg := nonneg_kernel
  symmetric := symmetric_kernel
  mass := mass_kernel
  chapman := chapman

end BCCK.ClosedHalfLineHeatKernel
