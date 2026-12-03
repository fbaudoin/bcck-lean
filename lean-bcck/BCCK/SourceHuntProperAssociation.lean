module
public import BCCK.HeatRowsJointContinuity
public import BCCK.HeatL2Operator
public import BCCK.SourceHeatKernelProperties

/-! # Positive-time proper association for the original given Hunt laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHuntProperAssociation

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)

include k in
omit [MetricSpace X] in
private theorem measurable_slice (t : ℝ) : Measurable (Function.uncurry (p t)) :=
  k.measurable.comp (measurable_const.prodMk measurable_id)

include k in
omit [MetricSpace X] in
/-- The actual time coordinate has the original heat-density measure, as a
measure, because the source equality holds on every Borel set. -/
theorem map_eq_heat_row (t : ℝ≥0) (ht : 0 < t) (x : X) :
    (d.law x).map (d.path t) = HeatL2Operator.rowMeasure μ (p t) x := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  let : IsProbabilityMeasure (d.law x) := d.probability x
  let : IsProbabilityMeasure (HeatL2Operator.rowMeasure μ (p t) x) :=
    HeatL2Operator.row_probability μ (p t) (k.nonneg t ht') (k.mass t ht') x
  ext A hA
  rw [Measure.map_apply (d.measurable_path t) hA]
  have hleft : d.law x (d.path t ⁻¹' A) ≠ ∞ := measure_ne_top _ _
  have hright : HeatL2Operator.rowMeasure μ (p t) x A ≠ ∞ := measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' hleft hright).mp
  rw [show (d.law x (d.path t ⁻¹' A)).toReal = ∫ y in A, p t x y ∂μ from d.density t ht x A hA]
  rw [HeatL2Operator.rowMeasure, withDensity_apply _ hA]
  have hi := (HeatL2Operator.integrable_kernel_row μ (p t) (k.mass t ht') x).integrableOn (s := A)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (k.nonneg t ht' x))]
  exact (ENNReal.toReal_ofReal (integral_nonneg (k.nonneg t ht' x))).symm

include k in
omit [MetricSpace X] in
/-- At positive times every null spatial event is a null state event from each start. -/
theorem map_absolutelyContinuous (t : ℝ≥0) (ht : 0 < t) (x : X) :
    (d.law x).map (d.path t) ≪ μ := by
  rw [map_eq_heat_row μ p k d t ht x,HeatL2Operator.rowMeasure]
  exact withDensity_absolutelyContinuous _ _

include k in
omit [MetricSpace X] in
/-- The expected value of any measurable state test is its actual heat integral. -/
theorem integral_eq_heat (t : ℝ≥0) (ht : 0 < t) (x : X) (f : X → ℝ) (hf : Measurable f) :
    (∫ ω, f (d.path t ω) ∂d.law x) = ∫ y, p t x y * f y ∂μ := by
  rw [← integral_map (d.measurable_path t).aemeasurable hf.aestronglyMeasurable,
    map_eq_heat_row μ p k d t ht x]
  exact HeatL2Operator.integral_rowMeasure μ (p t) (measurable_slice μ p k t)
    (k.nonneg t (NNReal.coe_pos.mpr ht)) f x

omit [MetricSpace X] in
/-- All original L² test functions have genuine integrable path sections at
 every positive time, and their path average equals the original L² pairing. -/
theorem integral_eq_row_inner (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) (x : X) :
    Integrable (fun ω ↦ f (d.path t ω)) (d.law x) ∧
    (∫ ω, f (d.path t ω) ∂d.law x) =
      inner ℝ (HeatRows.row μ p k.measurable k.symmetric k.chapman t (NNReal.coe_pos.mpr ht) x) f := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hf : Measurable (f : X → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hx := map_eq_heat_row μ p k d t ht x
  have hi : Integrable (fun y ↦ p t x y * f y) μ := by
    have hm : MemLp (fun y ↦ p t x y * f y) 1 μ :=
      (HeatRows.memLp_row μ p k.measurable k.symmetric k.chapman t ht' x).mul (Lp.memLp f)
    exact memLp_one_iff_integrable.mp hm
  constructor
  · apply (integrable_map_measure hf.aestronglyMeasurable (d.measurable_path t).aemeasurable).mp
    rw [hx,HeatL2Operator.rowMeasure,integrable_withDensity_iff_integrable_smul'
      (HeatL2Operator.measurable_density (p t) (measurable_slice μ p k t) x)
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    simpa only [ENNReal.toReal_ofReal (k.nonneg t ht' x _),smul_eq_mul] using hi
  · rw [← integral_map (d.measurable_path t).aemeasurable hf.aestronglyMeasurable,hx,
      HeatL2Operator.integral_rowMeasure μ (p t) (measurable_slice μ p k t) (k.nonneg t ht') f x,
      PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [HeatRows.row_ae μ p k.measurable k.symmetric k.chapman t ht' x] with y hy
    rw [hy]

include k in
/-- The original positive-time Hunt averages are continuous representatives
of the original semigroup on L². In particular each is quasi-continuous
for the original capacity, with the empty exceptional open set. -/
theorem proper_association (s : SourceHeatKernelProperties.SemigroupData μ p)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1})
    (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    Continuous (fun x ↦ ∫ ω, f (d.path t ω) ∂d.law x) ∧
      (s.operator t f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ ω, f (d.path t ω) ∂d.law x) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hcont : Continuous (fun a : X × X ↦ p ((t : ℝ) + t) a.1 a.2) :=
    hp.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ add_pos ht' ht')
  constructor
  · simp_rw [(integral_eq_row_inner μ p k d t ht f _).2]
    exact (HeatRows.continuous_row μ p k.measurable k.symmetric k.chapman t ht' hcont).inner
      continuous_const
  · refine (s.kernel t ht f).trans (Eventually.of_forall (fun x ↦ ?_))
    change (∫ y, p t x y * f y ∂μ) = ∫ ω, f (d.path t ω) ∂d.law x
    rw [← HeatL2Operator.integral_rowMeasure μ (p t) (measurable_slice μ p k t) (k.nonneg t ht') f x,
      ← map_eq_heat_row μ p k d t ht x,
      integral_map (d.measurable_path t).aemeasurable (Lp.stronglyMeasurable f).aestronglyMeasurable]

end BCCK.SourceHuntProperAssociation
