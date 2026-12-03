module
public import BCCK.GasketIntrinsicBorel
public import BCCK.GasketSpatialCovers

/-! # Finite mass of the actual intrinsic gasket cells -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 800000

namespace BCCK.GasketHausdorffFinite
open GasketDilationSpace GasketIntrinsicMetric GasketIntrinsicBorel GasketSpatialCovers
  GasketInfinitePaths GasketSetCorollaries GasketCompactSet

local notation "d" => hausdorffExponent
local notation "I" => GasketIntrinsicMetric.metric
local notation "EI" => (@MetricSpace.toEMetricSpace Space I)
local notation "μ" => intrinsicHausdorff
local notation "K" => embeddedCompact
local notation "C" => (16*(Metric.diam (compact : Set Plane))^2)

theorem half_factor (n : ℕ) :
    (ENNReal.ofReal ((1/2:ℝ)^n))^d = (3:ℝ≥0∞)⁻¹^n := by
  have e := factor (-(n:ℤ))
  simp only [zpow_neg,zpow_natCast] at e
  rw [one_div,inv_pow,e,ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num) _),
    ENNReal.ofReal_pow (by norm_num),ENNReal.inv_pow]
  norm_num

private theorem diam_bound (n : ℕ) (v : Words n) :
    @Metric.ediam Space ((I).toPseudoMetricSpace.toPseudoEMetricSpace.toEDist) (cell n v) ≤
      ENNReal.ofReal (C*(1/2:ℝ)^n) := by
  apply @Metric.ediam_le_of_forall_dist_le Space (cell n v) (I).toPseudoMetricSpace
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact intrinsic_cellMap_le n v x y

/-- The actual compact gasket has finite intrinsic d-dimensional Hausdorff mass. -/
theorem compact_lt_top : μ K < ∞ := by
  let r := fun n : ℕ ↦ ENNReal.ofReal (C*(1/2:ℝ)^n)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul C
  rw [mul_zero] at h
  have hr : Tendsto r atTop (𝓝 0) := by
    have h' := (ENNReal.continuous_ofReal.tendsto 0).comp h
    simpa only [r,Function.comp_def,ENNReal.ofReal_zero] using h'
  have hC := @Measure.hausdorffMeasure_le_liminf_sum Space EI
    (inferInstance : MeasurableSpace Space) compatible ℕ Words _ d K atTop r hr cell
    (Eventually.of_forall diam_bound)
    (Eventually.of_forall (fun n ↦ (cover n).le))
  change μ K ≤ _ at hC
  have hFinite : (ENNReal.ofReal C)^d < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg exponent_pos.le ENNReal.ofReal_ne_top
  refine (hC.trans ?_).trans_lt hFinite
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  let A := (ENNReal.ofReal C)^d
  calc
    _ ≤ ∑ _ : Words n, A*(3:ℝ≥0∞)⁻¹^n := by
      apply Finset.sum_le_sum
      intro v _
      have hv := ENNReal.rpow_le_rpow (diam_bound n v) exponent_pos.le
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C),
        ENNReal.mul_rpow_of_nonneg _ _ exponent_pos.le,half_factor] at hv
      exact hv
    _ = A := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [mul_left_comm,← mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,mul_one]

/-- Each actual expanded compact has its exact intrinsic Hausdorff mass factor. -/
theorem image_mass (n : ℤ) : μ (dilation n '' K) =
    ENNReal.ofReal ((3:ℝ)^n) * μ K := by
  rw [← factor]
  exact @HausdorffDilationMeasure.image Space I (inferInstance : MeasurableSpace Space) compatible
    (dilation n) ((2:ℝ)^n) (zpow_pos (by norm_num) _) (distance_dilation n) d exponent_pos.le K

/-- The countable union of genuine finite-mass expanded compacts gives sigma-finiteness. -/
theorem sigmaFinite : SigmaFinite μ := by
  refine ⟨⟨{
    set := fun m : ℕ ↦ dilation (m:ℤ) '' K
    set_mem := fun _ ↦ mem_univ _
    finite := fun m ↦ ?_
    spanning := ?_ }⟩⟩
  · rw [image_mass]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top compact_lt_top
  · apply eq_univ_of_forall
    intro x
    obtain ⟨m,y,he⟩ := exists_cell x
    exact mem_iUnion.mpr ⟨m,inclusion y,mem_range_self _,he⟩

end BCCK.GasketHausdorffFinite
