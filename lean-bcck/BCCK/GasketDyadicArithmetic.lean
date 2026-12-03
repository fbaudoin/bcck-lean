module
public import BCCK.GasketHeatEvaluation

/-! # Exact dyadic powers in the normalized gasket form and measure -/

@[expose] public section
noncomputable section

namespace BCCK.GasketDyadicArithmetic
open GasketDimensions GasketLocalResistance GasketHeatEvaluation

theorem scale_hausdorff (m : ℤ) : ((2:ℝ)^m)^hausdorff = (3:ℝ)^m := by
  rw [← Real.rpow_zpow_comm (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  unfold hausdorff GasketSetCorollaries.hausdorffExponent
  rw [Real.rpow_def_of_pos (by norm_num),mul_comm (Real.log 2),div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    Real.exp_log (by norm_num)]

theorem scale_walk (m : ℤ) : ((2:ℝ)^m)^walk = (5:ℝ)^m := by
  rw [← Real.rpow_zpow_comm (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  unfold walk
  rw [Real.rpow_def_of_pos (by norm_num),mul_comm (Real.log 2),div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    Real.exp_log (by norm_num)]

theorem scale_resistance (m : ℤ) : ((2:ℝ)^m)^resistanceExponent = (5/3:ℝ)^m := by
  rw [← Real.rpow_zpow_comm (by norm_num : (0:ℝ) ≤ 2),scale_rpow]

theorem scale_distance_inverse (m : ℤ) : (2:ℝ)^(-m) = ((2:ℝ)^m)⁻¹ :=
  zpow_neg _ _

theorem scale_energy (m : ℤ) :
    (5/3:ℝ)^(-m) = ((2:ℝ)^m)^(-resistanceExponent) := by
  rw [Real.rpow_neg (by positivity),scale_resistance,zpow_neg]

/-- An energy factor divided by the normalized mass factor is the inverse walk-time factor. -/
theorem scale_energy_div_mass (m : ℤ) :
    (5/3:ℝ)^(-m)/(3:ℝ)^m = ((2:ℝ)^m)^(-walk) := by
  rw [Real.rpow_neg (by positivity),scale_walk]
  calc
    _ = (((5/3:ℝ)⁻¹)/3)^m := by rw [zpow_neg,div_zpow ((5/3:ℝ)⁻¹),inv_zpow]
    _ = ((5:ℝ)^m)⁻¹ := by rw [show ((5/3:ℝ)⁻¹)/3 = (5:ℝ)⁻¹ by norm_num,inv_zpow]

theorem weighted_mass_term (c : ℝ) (m : ℤ) :
    (5/3:ℝ)^(-m)*(c/(3:ℝ)^m) = c*((2:ℝ)^m)^(-walk) := by
  rw [← scale_energy_div_mass]
  ring

theorem inverse_time_term (c t : ℝ) (m : ℤ) :
    c*t/((2:ℝ)^m)^walk = c*t*((2:ℝ)^m)^(-walk) := by
  rw [Real.rpow_neg (by positivity),div_eq_mul_inv]

end BCCK.GasketDyadicArithmetic
