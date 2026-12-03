module
public import BCCK.RieszNoiseDilation

/-! # The exact gasket normalization and effective coupling -/

@[expose] public section
noncomputable section

namespace BCCK.GasketNoiseFactors

/-- Time and original colored spatial normalization combine to the source factor. -/
theorem normalization (n : ℤ) (α : ℝ) :
    Real.sqrt ((5:ℝ)^n) * (Real.sqrt ((3:ℝ)^n) * (((5:ℝ)^n)^α)) =
      (5:ℝ)^((n:ℝ)*(1+2*α)/2) * (3:ℝ)^((n:ℝ)/2) := by
  have h₅ : 0 < (5:ℝ) := by norm_num
  have h₃ : 0 ≤ (3:ℝ) := by norm_num
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_intCast_mul h₅.le, ← Real.rpow_intCast_mul h₃]
  rw [mul_comm ((3:ℝ)^((n:ℝ)*(1/2))) _, ← mul_assoc, ← Real.rpow_add h₅]
  congr 2 <;> ring

/-- The heat prefactor times noise rescaling yields the precise effective coupling. -/
theorem coupling (n : ℤ) (α β : ℝ) :
    β * (((3:ℝ)^n)⁻¹ *
      (Real.sqrt ((5:ℝ)^n) * (Real.sqrt ((3:ℝ)^n) * (((5:ℝ)^n)^α)))) =
      β * (((5:ℝ)^(1+2*α)/3)^((n:ℝ)/2)) := by
  have h₅ : 0 < (5:ℝ) := by norm_num
  have h₃ : 0 < (3:ℝ) := by norm_num
  rw [normalization, Real.div_rpow (Real.rpow_nonneg h₅.le _) h₃.le,
    ← Real.rpow_mul h₅.le, show (1+2*α)*((n:ℝ)/2) = (n:ℝ)*(1+2*α)/2 by ring]
  congr 1
  rw [← zpow_neg, ← Real.rpow_intCast, Int.cast_neg, mul_left_comm,
    ← Real.rpow_add h₃, show -(n:ℝ)+(n:ℝ)/2 = -((n:ℝ)/2) by ring, Real.rpow_neg h₃.le,
    div_eq_mul_inv]
  rfl

end BCCK.GasketNoiseFactors
