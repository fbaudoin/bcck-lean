module
public import BCCK.GasketDilationSpace
public import BCCK.HausdorffDilationMeasure

/-! # Exact source gasket set scaling and the Hausdorff scaling coefficient -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketSetCorollaries
open GasketCompactSet GasketDilationSpace

/-- The ambient image under multiplication by two is precisely the same infinite gasket. -/
theorem double_carrier : (fun x : Plane ↦ (2:ℝ) • x) '' carrier = carrier := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact double_mem hy
  · intro hx
    refine ⟨(1/2:ℝ) • x,half_mem hx,?_⟩
    change (2:ℝ) • ((1/2:ℝ) • x) = x
    rw [← mul_smul]
    norm_num

/-- The original Hausdorff dimension parameter used in gasket scaling. -/
def hausdorffExponent : ℝ := Real.log 3/Real.log 2

theorem exponent_pos : 0 < hausdorffExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The exact factor of the integer two-dilation at the source Hausdorff exponent. -/
theorem factor (n : ℤ) :
    (ENNReal.ofReal ((2:ℝ)^n))^hausdorffExponent = ENNReal.ofReal ((3:ℝ)^n) := by
  rw [ENNReal.ofReal_rpow_of_nonneg
    (show 0 ≤ (2:ℝ)^n from zpow_nonneg (by norm_num) _) exponent_pos.le]
  congr 1
  rw [← Real.rpow_intCast_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3)]
  congr 1
  unfold hausdorffExponent
  field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

/-- Every scalar multiple of Hausdorff measure on the Euclidean carrier has
the exact scaling under the actual integer dilation. -/
theorem euclidean_hausdorff_map (n : ℤ) (c : ℝ≥0∞) :
    c • μH[hausdorffExponent] = ENNReal.ofReal ((3:ℝ)^n) •
      (c • (μH[hausdorffExponent] : Measure Space)).map (dilation n) := by
  rw [← factor]
  exact HausdorffDilationMeasure.map (dilation n) ((2:ℝ)^n) (zpow_pos (by norm_num) _)
    (dist_dilation n) hausdorffExponent exponent_pos.le c

end BCCK.GasketSetCorollaries
