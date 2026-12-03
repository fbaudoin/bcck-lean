module
public import BCCK.ClosedHalfLineSemigroup
public import BCCK.ClosedHalfLineEvenExtension

/-! # The original reflected semigroup is the restriction of Gaussian heat to even classes -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineHeatIntertwining

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
open ClosedHalfLineEvenExtension ClosedHalfLineHeatKernel
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "p" => EuclideanGaussianSource.sourceKernel 1
local notation "q" => imageKernel
local notation "P" => (EuclideanGaussianSemigroup.semigroup 1).operator
local notation "Q" => semigroup.operator

theorem row_integral (t : ℝ≥0) (ht : 0 < t) (x : Line) (f : HalfLine → ℝ) (hf : Measurable f) :
    (∫ y, q t (fold x) y * f y ∂μ) = ∫ y, p t x y * f (fold y) ∂ν := by
  rw [← integral_transition t ht, ← row_of_fold,
    integral_map continuous_fold.measurable.aemeasurable hf.aestronglyMeasurable,
    EuclideanGaussianPath.transition, HeatProbabilityTransition.transition_pos _ _ _ t ht x]
  have hrow : Measurable (p t x) :=
    (EuclideanGaussianSource.properties 1).measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  change (∫ y, f (fold y) ∂(ν).withDensity (fun z ↦ ENNReal.ofReal (p t x z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hrow.ennreal_ofReal
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal ((EuclideanGaussianSource.properties 1).nonneg t ht x _),smul_eq_mul]

theorem extend_intertwines (t : ℝ≥0) (f : HalfL2) :
    extend (Q t f) = P t (extend f) := by
  by_cases ht : 0 < t
  · apply Lp.ext
    have hQ := quasi_fold.ae_eq_comp (semigroup.kernel t ht f)
    have hP := (EuclideanGaussianSemigroup.semigroup 1).kernel t ht (extend f)
    filter_upwards [coe_extend (Q t f),hQ,hP] with x he hq hp
    rw [he,hp]
    change _ = (∫ y, p t x y * extend f y ∂ν)
    rw [hq]
    simp only [Function.comp_apply]
    rw [row_integral t ht x f (Lp.stronglyMeasurable f).measurable]
    apply integral_congr_ae
    filter_upwards [coe_extend f] with y hy
    rw [hy]
    rfl
  · obtain rfl : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    rw [semigroup.zero,(EuclideanGaussianSemigroup.semigroup 1).zero]
    rfl

/-- The normalized even embedding intertwines the original operators at every time. -/
theorem isometry_intertwines (t : ℝ≥0) (f : HalfL2) :
    isometry (Q t f) = P t (isometry f) := by
  change (Real.sqrt 2)⁻¹ • extend (Q t f) = P t ((Real.sqrt 2)⁻¹ • extend f)
  rw [extend_intertwines,map_smul]

end BCCK.ClosedHalfLineHeatIntertwining
