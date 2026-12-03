module

public import BCCK.HarnackGrowingWindows

/-! # Explicit Harnack time windows at the source walk scale -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.HarnackPowerTime
open HarnackGrowingWindows ParabolicHarnackCylinders

def timeFactor (dw k : ℝ) : ℝ := 3*k^(1/dw)

def spatialFactor (dw α : ℝ) : ℝ := 4+2*(6*3^dw/α)^(1/dw)

theorem factor_pos {dw k : ℝ} (hk : 0 < k) : 0 < timeFactor dw k :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos hk _)

theorem factor_lt {dw k l : ℝ} (hdw : 0 < dw) (hk : 0 ≤ k) (h : k < l) :
    timeFactor dw k < timeFactor dw l :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hk h (one_div_pos.mpr hdw)) (by norm_num)

theorem spatial_four_le {dw α : ℝ} (hα : 0 < α) :
    4 ≤ spatialFactor dw α := by
  have h : 0 ≤ (6*3^dw/α)^(1/dw) := Real.rpow_nonneg (by positivity) _
  unfold spatialFactor
  linarith

/-- These are admissible source weak PHI parameters for every positive
power scale and positive lower-kernel time cutoff. -/
def parameters (dw α C : ℝ) (hdw : 0 < dw) (hα : 0 < α) (hC : 0 < C) : Parameters where
  c₁ := timeFactor dw 2
  c₂ := timeFactor dw 3
  c₃ := timeFactor dw 5
  c₄ := timeFactor dw 6
  c₅ := spatialFactor dw α
  C := C
  c₁_pos := factor_pos (by norm_num)
  c₁_lt_c₂ := factor_lt hdw (by norm_num) (by norm_num)
  c₂_lt_c₃ := factor_lt hdw (by norm_num) (by norm_num)
  c₃_lt_c₄ := factor_lt hdw (by norm_num) (by norm_num)
  c₅_one := by linarith [spatial_four_le (dw := dw) hα]
  C_pos := hC

/-- The time parameter is the exact multiple of the chosen walk scale. -/
theorem time_power (dw k R : ℝ) (hdw : 0 < dw) (hk : 0 < k) (hR : 0 < R) :
    (timeFactor dw k*R)^dw = k*(3*R)^dw := by
  have he : timeFactor dw k*R = k^(1/dw)*(3*R) := by unfold timeFactor; ring
  rw [he,Real.mul_rpow (Real.rpow_nonneg hk.le _) (by positivity)]
  rw [← Real.rpow_mul hk.le,div_mul_cancel₀ _ hdw.ne',Real.rpow_one]

/-- The entire growing early band remains one full walk-scale unit before
the later band and within the original caloric cylinder. -/
theorem early_band (dw R s : ℝ) (hdw : 0 < dw) (hR : 0 < R) (n : ℕ) :
    let L := (3*R)^dw
    let a := s-6*L+2*L
    let b := s-6*L+3*L
    times dw R a b n ⊆ Ioo (s-6*L) (s-6*L+4*L) := by
  dsimp only
  have hL : 0 < (3*R)^dw := Real.rpow_pos_of_pos (by positivity) _
  have hle : R^dw ≤ (3*R)^dw := Real.rpow_le_rpow hR.le (by linarith) hdw.le
  apply (time_outer dw R _ _ hR n).trans
  apply Ioo_subset_Ioo <;> linarith

/-- The far boundary buffer is large enough for the genuine killed density
lower estimate throughout the whole source time window. -/
theorem spatial_time (dw α R : ℝ) (hdw : 0 < dw) (hα : 0 < α) (hR : 0 < R) :
    6*(3*R)^dw ≤ α*(spatialFactor dw α * R/2)^dw := by
  let q := (6*3^dw/α)^(1/dw)
  have hb : 0 < 6*3^dw/α := by positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hb _
  have he : q^dw = 6*3^dw/α := by
    dsimp [q]
    rw [← Real.rpow_mul hb.le,div_mul_cancel₀ _ hdw.ne',Real.rpow_one]
  have h0 : q*R ≤ spatialFactor dw α * R/2 := by
    have hh : q ≤ spatialFactor dw α/2 := by dsimp [spatialFactor,q]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hh hR.le]
  calc
    _ = α*((q*R)^dw) := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) hR.le,Real.mul_rpow hq.le hR.le,he]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hq.le hR.le) h0 hdw.le) hα.le

end BCCK.HarnackPowerTime
