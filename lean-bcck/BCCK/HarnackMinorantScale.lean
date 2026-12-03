module

public import BCCK.HarnackPowerTime
public import BCCK.SourceBallHuntNearDiagonal

/-! # The exact uniform killed heat lower bound on separated Harnack bands -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.HarnackMinorantScale
open HarnackPowerTime

variable {X : Type*} [MetricSpace X]

/-- The two source Harnack bands give both the near-diagonal distance
condition and the time buffer of the actual killed-kernel estimate. -/
theorem bound (K : X → ℝ → ℝ≥0 → X → X → ℝ) (dw dh r α k : ℝ)
    (hdw : 0 < dw) (hr : 0 ≤ r) (hdim : dw*r = dh) (hα : 0 < α) (hk : 0 < k)
    (hK : ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t → ∀ δ > 0, ∀ y,
      dist x z < R → δ ≤ R-dist y z → (t:ℝ) ≤ α*δ^dw → dist x y^dw ≤ (t:ℝ) →
      k*(t:ℝ)^(-r) ≤ K z R t x y)
    (z x y : X) (R t : ℝ) (hR : 0 < R) (hx : x ∈ Metric.ball z R)
    (hy : y ∈ Metric.ball z (2*R)) (ht₁ : (3*R)^dw ≤ t) (ht₂ : t ≤ 6*(3*R)^dw) :
    (k*(6*3^dw)^(-r))*R^(-dh) ≤ K z (spatialFactor dw α *R) t.toNNReal x y := by
  let W := spatialFactor dw α *R
  have hW : 4*R ≤ W := mul_le_mul_of_nonneg_right (spatial_four_le (dw := dw) hα) hR.le
  have hW₀ : 0 < W := by linarith
  have ht : 0 < t := (Real.rpow_pos_of_pos (by positivity) dw).trans_le ht₁
  have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hxt : dist x z < W := (Metric.mem_ball.mp hx).trans_le (by linarith)
  have hyt : W/2 ≤ W-dist y z := by linarith [Metric.mem_ball.mp hy]
  have hv : dist x y ≤ 3*R := by
    have hh := dist_triangle x z y
    rw [dist_comm z y] at hh
    linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy]
  have htime : t ≤ α*(W/2)^dw := ht₂.trans (spatial_time dw α R hdw hα hR)
  have hnear : dist x y^dw ≤ t := (Real.rpow_le_rpow dist_nonneg hv hdw.le).trans ht₁
  have hh := hK x z W t.toNNReal ht' (W/2) (half_pos hW₀) y hxt hyt
    (by simpa only [Real.coe_toNNReal _ ht.le] using htime)
    (by simpa only [Real.coe_toNNReal _ ht.le] using hnear)
  rw [Real.coe_toNNReal _ ht.le] at hh
  have hs : (6*(3*R)^dw)^(-r) = (6*3^dw)^(-r)*R^(-dh) := by
    rw [Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) hR.le,← mul_assoc,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _),← Real.rpow_mul hR.le]
    have he : dw*(-r) = -dh := by rw [mul_neg,hdim]
    rw [he]
  rw [mul_assoc,← hs]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht ht₂ (neg_nonpos.mpr hr)) hk.le).trans hh

end BCCK.HarnackMinorantScale
