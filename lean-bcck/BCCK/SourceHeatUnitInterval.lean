module
public import BCCK.SourceHuntProperAssociation

/-! # The original heat operators preserve the unit interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatUnitInterval

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)

include k in
/-- Genuine positive-time row integrals of bounded-interval L² classes stay in that interval. -/
theorem heat_unit (t : ℝ≥0) (ht : 0 < t) (v : Lp ℝ 2 μ)
    (hv : ∀ᵐ y ∂μ, v y ∈ Icc (0:ℝ) 1) (x : X) :
    (∫ y, p t x y * v y ∂μ) ∈ Icc (0:ℝ) 1 := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hm : MemLp (fun y ↦ p t x y * v y) 1 μ :=
    (HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman t ht' x).mul (Lp.memLp v)
  have hi := HeatL2Operator.integrable_kernel_row μ (p t) (k.mass t ht') x
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hv] with y hy
    exact mul_nonneg (k.nonneg t ht' x y) hy.1
  · rw [← k.mass t ht' x]
    apply integral_mono_ae (memLp_one_iff_integrable.mp hm) hi
    filter_upwards [hv] with y hy
    exact (mul_le_mul_of_nonneg_left hy.2 (k.nonneg t ht' x y)).trans_eq (mul_one _)

include k in
/-- The given semigroup preserves the actual almost-everywhere unit interval at all times. -/
theorem operator_unit (s : SourceHeatKernelProperties.SemigroupData μ p)
    (t : ℝ≥0) (v : Lp ℝ 2 μ) (hv : ∀ᵐ y ∂μ, v y ∈ Icc (0:ℝ) 1) :
    ∀ᵐ y ∂μ, s.operator t v y ∈ Icc (0:ℝ) 1 := by
  by_cases ht : 0 < t
  · filter_upwards [s.kernel t ht v] with x hx
    rw [hx]
    exact heat_unit μ p k t ht v hv x
  · have hz : t = 0 := le_antisymm (le_of_not_gt ht) (by positivity)
    simpa only [hz,s.zero,ContinuousLinearMap.id_apply] using hv

end BCCK.SourceHeatUnitInterval
