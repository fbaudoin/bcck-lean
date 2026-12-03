module
public import BCCK.GasketMetricComparison
public import BCCK.GasketSetCorollaries

/-! # The original gasket Borel space and intrinsic Hausdorff scaling -/

@[expose] public section
open Set MeasureTheory
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 850000

namespace BCCK.GasketIntrinsicBorel
open GasketDilationSpace GasketIntrinsicMetric GasketSetCorollaries

local notation "E" => (inferInstance : MetricSpace Space)
local notation "I" => GasketIntrinsicMetric.metric
local notation "ET" => (@UniformSpace.toTopologicalSpace Space (@PseudoMetricSpace.toUniformSpace Space (@MetricSpace.toPseudoMetricSpace Space E)))
local notation "IT" => (@UniformSpace.toTopologicalSpace Space (@PseudoMetricSpace.toUniformSpace Space (@MetricSpace.toPseudoMetricSpace Space I)))

private theorem forward : @Continuous Space Space ET IT id := by
  obtain ⟨C,hC,h⟩ := GasketMetricComparison.comparable
  apply (@Metric.continuous_iff Space Space (E).toPseudoMetricSpace (I).toPseudoMetricSpace id).mpr
  intro x ε hε
  refine ⟨ε/C,div_pos hε hC,?_⟩
  intro y hy
  change dist y x < ε/C at hy
  change GasketIntrinsicMetric.distance y x < ε
  have he : C*dist y x < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hy
  exact ((h y x).2).trans_lt he

private theorem backward : @Continuous Space Space IT ET id := by
  apply (@Metric.continuous_iff Space Space (I).toPseudoMetricSpace (E).toPseudoMetricSpace id).mpr
  intro x ε hε
  refine ⟨ε,hε,?_⟩
  intro y hy
  exact (euclidean_le y x).trans_lt hy

/-- The original Euclidean and genuine shortest-path topologies coincide. -/
theorem topology_eq : IT = ET :=
  le_antisymm (continuous_id_iff_le.mp backward) (continuous_id_iff_le.mp forward)

/-- The original measurable carrier is Borel also for the genuine shortest-path metric. -/
theorem compatible : @BorelSpace Space IT (inferInstance : MeasurableSpace Space) := by
  have h : @BorelSpace Space ET (inferInstance : MeasurableSpace Space) := inferInstance
  rwa [topology_eq]

/-- The actual Hausdorff measure of the genuine intrinsic metric. -/
def intrinsicHausdorff : Measure Space :=
  @Measure.hausdorffMeasure Space (@MetricSpace.toEMetricSpace Space I)
    (inferInstance : MeasurableSpace Space) compatible hausdorffExponent

/-- Every scalar multiple of the actual intrinsic Hausdorff measure has the
original exact integer mass scaling, including negative integers. -/
theorem intrinsic_measure_dilation (n : ℤ) (c : ℝ≥0∞) :
    c • intrinsicHausdorff = ENNReal.ofReal ((3:ℝ)^n) •
      (c • intrinsicHausdorff).map (dilation n) := by
  rw [← factor]
  exact @HausdorffDilationMeasure.map Space I (inferInstance : MeasurableSpace Space) compatible (dilation n) ((2:ℝ)^n) (zpow_pos (by norm_num) _)
    (distance_dilation n) hausdorffExponent exponent_pos.le c

end BCCK.GasketIntrinsicBorel
