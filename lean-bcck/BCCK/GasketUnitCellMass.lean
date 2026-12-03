module
public import BCCK.GasketUnitCellPartition

/-! # Uniform positive normalized mass of each literal physical unit cell -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketUnitCellMass
open GasketDilationSpace GasketSpatialCovers GasketSetCorollaries
open GasketUnitCellPartition GasketNormalizedMeasure

local notation "μ" => normalized
local notation "dh" => hausdorffExponent

/-- The exact normalized mass dilation on the cells that make up each expanded copy. -/
theorem physical_mass (n : ℕ) (v : Words n) :
    μ (cellSet n v) = (3:ℝ≥0∞)^n * μ (cell n v) := by
  rw [cellSet_eq_image,image_mass,zpow_natCast,
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat]

theorem unit_mass_bounds :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ (n : ℕ) (v : Words n),
      1 ≤ C * μ (cellSet n v) ∧ μ (cellSet n v) ≤ C := by
  obtain ⟨c,hc,h⟩ := GasketCellMassComparison.bounds
  let C := (ENNReal.ofReal c)^dh
  have hC : 0 < C := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top
  have hCt : C < ∞ := ENNReal.rpow_lt_top_of_nonneg exponent_pos.le ENNReal.ofReal_ne_top
  refine ⟨C,hC,hCt,fun n v ↦ ⟨?_,?_⟩⟩
  · have hl := (h n v).1
    rw [ENNReal.ofReal_mul hc.le,ENNReal.mul_rpow_of_nonneg _ _ exponent_pos.le,
      GasketUnitVolume.two_pow_factor,mul_assoc,← physical_mass] at hl
    exact hl
  · have hU := mul_le_mul' (le_refl ((3:ℝ≥0∞)^n)) (h n v).2
    rw [← physical_mass,mul_left_comm,← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow,mul_one] at hU
    exact hU

/-- The real normalized cell volumes are bounded below by a single positive number. -/
theorem real_mass_lower :
    ∃ v : ℝ, 0 < v ∧ ∀ n (w : Words n), v ≤ (μ).real (cellSet n w) := by
  obtain ⟨C,hC,hCt,h⟩ := unit_mass_bounds
  have hr : 0 < C.toReal := ENNReal.toReal_pos hC.ne' hCt.ne
  refine ⟨1/C.toReal,by positivity,fun n w ↦ ?_⟩
  have hμt : μ (cellSet n w) < ∞ := ((h n w).2).trans_lt hCt
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hCt.ne hμt.ne) ((h n w).1)
  rw [ENNReal.toReal_one,ENNReal.toReal_mul] at hl
  apply (div_le_iff₀ hr).mpr
  rw [mul_comm]
  exact hl

end BCCK.GasketUnitCellMass
