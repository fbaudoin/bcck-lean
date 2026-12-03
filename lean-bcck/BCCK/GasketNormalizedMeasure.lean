module
public import BCCK.GasketHausdorffLower
public import BCCK.GasketDigitProbability

/-! # Normalized Hausdorff measure for the genuine intrinsic gasket metric -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketNormalizedMeasure
open GasketDilationSpace GasketIntrinsicBorel GasketSpatialCovers GasketSetCorollaries

/-- The actual compact gasket has nonzero Hausdorff mass in the intrinsic metric. -/
theorem compact_mass_ne_zero : intrinsicHausdorff embeddedCompact ≠ 0 := by
  let sample : GasketCoding.Digits → Space :=
    GasketInfinitePaths.inclusion ∘ GasketCoding.coding
  let trunc (n : ℕ) (a : GasketCoding.Digits) : Words n := fun i ↦ a i.val
  have hm : Measurable sample :=
    GasketInfinitePaths.lipschitz_inclusion.continuous.measurable.comp GasketCoding.measurable_coding
  apply GasketHausdorffLower.compact_ne_zero GasketDigitProbability.probability sample hm trunc
  · intro n a
    have ha : a ∈ GasketDigitProbability.prefixCylinder (trunc n a) := fun _ ↦ rfl
    obtain ⟨x,hx,he⟩ := GasketDigitProbability.coding_mem_prefix (trunc n a) ha
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  · intro n w
    have he : {a | trunc n a = w} = GasketDigitProbability.prefixCylinder w := by
      ext a
      exact ⟨fun h i ↦ congrFun h i,fun h ↦ funext h⟩
    rw [he,GasketDigitProbability.prefixCylinder_mass]

/-- The actual measure is normalized by the compact's positive finite intrinsic mass. -/
def normalized : Measure Space :=
  (intrinsicHausdorff embeddedCompact)⁻¹ • intrinsicHausdorff

theorem compact_mass : normalized embeddedCompact = 1 := by
  rw [normalized,smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel compact_mass_ne_zero GasketHausdorffFinite.compact_lt_top.ne

/-- The original integer dilations multiply the normalized Hausdorff measure by (3^n). -/
theorem dilation_measure (n : ℤ) :
    normalized = ENNReal.ofReal ((3:ℝ)^n) • normalized.map (dilation n) :=
  intrinsic_measure_dilation n (intrinsicHausdorff embeddedCompact)⁻¹

theorem image_mass (n : ℤ) (A : Set Space) :
    normalized (dilation n '' A) = ENNReal.ofReal ((3:ℝ)^n) * normalized A := by
  have h : intrinsicHausdorff (dilation n '' A) =
      ENNReal.ofReal ((3:ℝ)^n) * intrinsicHausdorff A := by
    rw [← factor]
    exact @HausdorffDilationMeasure.image Space GasketIntrinsicMetric.metric
      (inferInstance : MeasurableSpace Space) compatible
      (dilation n) ((2:ℝ)^n) (zpow_pos (by norm_num) _)
      (GasketIntrinsicMetric.distance_dilation n) hausdorffExponent exponent_pos.le A
  rw [normalized,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,h,mul_left_comm]

theorem sigmaFinite : SigmaFinite normalized := by
  obtain ⟨s⟩ := GasketHausdorffFinite.sigmaFinite.out
  refine ⟨⟨{ set := s.set, set_mem := s.set_mem, spanning := s.spanning, finite := fun n ↦ ?_ }⟩⟩
  rw [normalized,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ((ENNReal.inv_ne_top.mpr compact_mass_ne_zero).lt_top) (s.finite n)

end BCCK.GasketNormalizedMeasure
