module

public import BCCK.GasketWeakBakryEmeryOptimality

/-! # Strictly suboptimal weak Bakry–Émery exponents on the original gasket -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketSuboptimalWeakBakryEmery

/-- The weak Bakry–Émery estimate written using the supplied intrinsic distance. -/
def estimate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ) (d : X → X → ℝ) (dw κ B : ℝ) : Prop :=
  ∀ t > 0, ∀ f : X → ℝ, MemLp f ∞ μ → ∀ x y,
    |HeatSpatialSmoothing.average μ p t f x - HeatSpatialSmoothing.average μ p t f y| ≤
      B * (d x y) ^ κ * t ^ (-(κ / dw)) * lpNorm f ∞ μ

/-- Conservation controls large normalized distances, so each smaller positive exponent works. -/
theorem smaller {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ → X → X → ℝ) (d : X → X → ℝ) (dw κ η B : ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (hη : 0 < η) (hηκ : η ≤ κ) (hB : 0 < B)
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (hw : estimate μ p d dw κ B) : estimate μ p d dw η (max B 2) := by
  intro t ht f hf x y
  let R := d x y * t ^ (-1 / dw)
  have hR : 0 ≤ R := mul_nonneg (hd x y) (Real.rpow_nonneg ht.le _)
  have hscale (e : ℝ) : R ^ e = (d x y) ^ e * t ^ (-(e / dw)) := by
    dsimp [R]
    rw [Real.mul_rpow (hd x y) (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    rw [show (-1 / dw) * e = -(e / dw) by simp [div_eq_mul_inv, mul_comm]]
  show _ ≤ max B 2 * d x y ^ η * t ^ (-(η / dw)) * lpNorm f ∞ μ
  rw [mul_assoc (max B 2) (d x y ^ η), ← hscale]
  by_cases hsmall : R ≤ 1
  · have hpow := Real.rpow_le_rpow_of_exponent_ge' hR hsmall hη.le hηκ
    have hw' := hw t ht f hf x y
    rw [mul_assoc B (d x y ^ κ), ← hscale] at hw'
    exact hw'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left B 2) hpow (Real.rpow_nonneg hR κ)
        (hB.le.trans (le_max_left B 2))) lpNorm_nonneg)
  · have hpow := Real.one_le_rpow (le_of_not_ge hsmall) hη.le
    have hx := HeatSpatialSmoothing.norm_average_le μ p hn hmass t ht f hf x
    have hy := HeatSpatialSmoothing.norm_average_le μ p hn hmass t ht f hf y
    calc
      _ ≤ ‖HeatSpatialSmoothing.average μ p t f x‖ +
            ‖HeatSpatialSmoothing.average μ p t f y‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_sub_le _ _
      _ ≤ 2 * lpNorm f ∞ μ := by linarith
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
        simpa only [mul_one] using (mul_le_mul (le_max_right B 2) hpow
          (zero_le_one' ℝ) (zero_le_two.trans (le_max_right B 2)))

open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketIntrinsicMetric

local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
def admissible : Set ℝ := {κ : ℝ | ∃ C : ℝ, 0 < C ∧ estimate μ p distance walk κ C}

/-- The original gasket admits a structural exponent strictly below its exact largest exponent. -/
theorem exists_suboptimal :
    ∃ η κ : ℝ, 0 < η ∧ η < κ ∧ κ < 1 ∧ η ∈ admissible ∧ IsGreatest admissible κ := by
  let ρ := Real.log (5/3) / Real.log 2
  have hρ : 0 < ρ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hρ1 : ρ < 1 := (div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))
  have hbest : IsGreatest admissible ρ := GasketWeakBakryEmeryOptimality.largest_exponent
  obtain ⟨B, hB, hw⟩ := hbest.1
  refine ⟨ρ / 2, ρ, half_pos hρ, by linarith, hρ1, ?_, hbest⟩
  refine ⟨max B 2, hB.trans_le (le_max_left _ _), ?_⟩
  exact smaller μ p distance walk ρ (ρ / 2) B (fun _ _ => ENNReal.toReal_nonneg)
    (half_pos hρ) (by linarith) hB GasketCanonicalHeat.nonnegative_kernel
    GasketCanonicalHeat.integral_one hw

end BCCK.GasketSuboptimalWeakBakryEmery
