module

public import BCCK.GasketScaleCutoff

/-! # Effective resistance of the actual infinite gasket energy -/

@[expose] public section

open Set
open scoped ENNReal

noncomputable section

namespace BCCK.GasketEffectiveResistance

open GasketDilationSpace GasketLocalResistance

local notation "E" => GasketInfiniteEnergy.energy
local notation "d" => GasketIntrinsicMetric.distance
local notation "ρ" => resistanceExponent
local notation "K" => resistanceConstant
local notation "M" => GasketScaleCutoff.cutoffConstant

/-- Continuous original profiles of strictly positive finite energy. -/
abbrev Profile := {u : C(Space, ℝ) // 0 < E u ∧ E u < ∞}

/-- The original variational effective resistance, with no killing term. -/
def extended (x y : Space) : ℝ≥0∞ :=
  ⨆ u : Profile, ENNReal.ofReal ((u.val x - u.val y)^2 / (E u.val).toReal)

/-- The actual resistance is finite as a consequence of the original energy bound. -/
theorem extended_le (x y : Space) :
    extended x y ≤ ENNReal.ofReal (K^2 * d x y ^ ρ) := by
  unfold extended
  apply iSup_le
  intro u
  apply ENNReal.ofReal_le_ofReal
  have hE := ENNReal.toReal_pos u.property.1.ne' u.property.2.ne
  apply (div_le_iff₀ hE).mpr
  have h := pair_intrinsic_power u.val u.val.continuous u.property.2 x y
  have hd : 0 ≤ d x y := ENNReal.toReal_nonneg
  have hR : 0 ≤ K * d x y ^ (ρ / 2) * Real.sqrt (E u.val).toReal := by
    exact mul_nonneg (mul_nonneg resistanceConstant_pos.le (Real.rpow_nonneg hd _))
      (Real.sqrt_nonneg _)
  have hs := (sq_le_sq₀ (abs_nonneg _) hR).mpr h
  have hpow : (d x y ^ (ρ / 2)) ^ 2 = d x y ^ ρ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hd, show ρ / 2 * (2 : ℝ) = ρ by ring]
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, hpow] at hs
  exact hs

theorem extended_lt_top (x y : Space) : extended x y < ∞ :=
  (extended_le x y).trans_lt ENNReal.ofReal_lt_top

def resistance (x y : Space) : ℝ := (extended x y).toReal

/-- Upper comparison with the exact intrinsic resistance exponent. -/
theorem resistance_le (x y : Space) : resistance x y ≤ K^2 * d x y ^ ρ := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (extended_le x y)
  have hn : 0 ≤ K^2 * d x y ^ ρ :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [ENNReal.toReal_ofReal hn] at h
  exact h

/-- Each original continuously represented profile satisfies the variational inequality,
including the zero-energy case. -/
theorem square_sub_le (u : C(Space, ℝ)) (hE : E u < ∞) (x y : Space) :
    (u x - u y)^2 ≤ resistance x y * (E u).toReal := by
  by_cases he : E u = 0
  · have h := pair_intrinsic_power u u.continuous hE x y
    rw [he, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, abs_nonpos_iff] at h
    rw [h, zero_pow (by omega), he, ENNReal.toReal_zero, mul_zero]
  · let a : Profile := ⟨u, bot_lt_iff_ne_bot.mpr he, hE⟩
    have hsup := le_iSup (fun v : Profile ↦ ENNReal.ofReal ((v.val x-v.val y)^2 /
      (E v.val).toReal)) a
    have hpos : 0 < (E u).toReal := ENNReal.toReal_pos he hE.ne
    have h := ENNReal.toReal_mono (extended_lt_top x y).ne hsup
    rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hpos.le)] at h
    exact (div_le_iff₀ hpos).mp h

/-- The lower comparison follows from a cutoff with the actual support and actual energy scale. -/
theorem le_resistance (x y : Space) : M⁻¹ * d x y ^ ρ ≤ resistance x y := by
  by_cases hxy : x = y
  · subst y
    rw [GasketIntrinsicMetric.distance_self, Real.zero_rpow resistanceExponent_pos.ne', mul_zero]
    exact ENNReal.toReal_nonneg
  · have hd : 0 < d x y := (dist_pos.mpr hxy).trans_le (GasketIntrinsicMetric.euclidean_le x y)
    obtain ⟨u, -, hE, -, hux, hsup⟩ := GasketScaleCutoff.exists_cutoff x (d x y) hd
    have huy : u y = 0 := by
      by_contra h
      have hy := hsup (Function.mem_support.mpr h)
      change d y x < d x y at hy
      exact (lt_irrefl _) ((GasketIntrinsicMetric.distance_comm y x) ▸ hy)
    have hf := square_sub_le u (hE.trans_lt ENNReal.ofReal_lt_top) x y
    rw [hux, huy, sub_zero, one_pow] at hf
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    have hM : 0 < M := GasketScaleCutoff.cutoffConstant_pos
    rw [ENNReal.toReal_ofReal (mul_nonneg hM.le (Real.rpow_nonneg hd.le _))] at he
    have hbound := hf.trans (mul_le_mul_of_nonneg_left he (ENNReal.toReal_nonneg :
      0 ≤ resistance x y))
    have hp : 0 < M * d x y ^ (-ρ) := mul_pos hM (Real.rpow_pos_of_pos hd _)
    have hdiv := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hbound)
    rw [one_div, mul_inv, Real.rpow_neg hd.le, inv_inv] at hdiv
    exact hdiv

end BCCK.GasketEffectiveResistance
