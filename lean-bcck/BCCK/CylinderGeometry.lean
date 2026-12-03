module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Structural scales for the backward-cylinder killed-kernel minorant.
The constants precede every radius, time and spatial point. -/
@[expose] public section
noncomputable section
namespace BCCK.CylinderGeometry

/-- Explicit small scales make the time gap dominate all central distances while
remaining below the source killed-kernel boundary-gap threshold. -/
theorem exists_scales (θ dw : ℝ) (hθ : 0 < θ) (hdw : 1 ≤ dw) :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1/4 ∧
      0 < ε^dw - δ^dw ∧ (2*δ)^dw ≤ ε^dw - δ^dw ∧
      ε^dw ≤ θ*(1/4:ℝ)^dw := by
  let ε := min (1/4:ℝ) (θ^(1/dw)/8)
  let δ := ε/4
  have hdw0 : 0 < dw := zero_lt_one.trans_le hdw
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hθ _) (by norm_num))
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hδ1 : δ < 1/4 := by dsimp only [δ]; linarith
  have hE : 0 < ε^dw := Real.rpow_pos_of_pos hε _
  have hquarter : (1/4:ℝ)^dw ≤ 1/4 :=
    Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hdw
  have hhalf : (1/2:ℝ)^dw ≤ 1/2 :=
    Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hdw
  have hD : δ^dw ≤ ε^dw/4 := by
    dsimp only [δ]
    rw [div_eq_mul_inv, Real.mul_rpow hε.le (by norm_num)]
    convert mul_le_mul_of_nonneg_left hquarter hE.le using 1 <;> norm_num; ring
  have hN : (2*δ)^dw ≤ ε^dw/2 := by
    have he : 2*δ = ε*(1/2:ℝ) := by dsimp only [δ]; ring
    rw [he, Real.mul_rpow hε.le (by norm_num)]
    convert mul_le_mul_of_nonneg_left hhalf hE.le using 1; ring
  refine ⟨ε, δ, hε, hε1.trans_lt (by norm_num), hδ, hδ1, by linarith,
    by linarith, ?_⟩
  have hroot : 0 < θ^(1/dw) := Real.rpow_pos_of_pos hθ _
  have heps : ε ≤ θ^(1/dw)/4 := (min_le_right _ _).trans (by linarith)
  have h := Real.rpow_le_rpow hε.le heps hdw0.le
  rw [Real.div_rpow hroot.le (by norm_num), ← Real.rpow_mul hθ.le,
    div_mul_cancel₀ 1 hdw0.ne', Real.rpow_one] at h
  have he : θ / (4:ℝ)^dw = θ*(1/4:ℝ)^dw := by
    rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num), Real.one_rpow]
    ring
  exact h.trans_eq he

/-- The unit-scale inequalities hold at EVERY original positive radius. -/
theorem scaled_bounds (θ dw ε δ R : ℝ) (hR : 0 < R) (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : 0 < ε^dw - δ^dw) (hnear : (2*δ)^dw ≤ ε^dw - δ^dw)
    (htime : ε^dw ≤ θ*(1/4:ℝ)^dw) :
    0 < (ε*R)^dw - (δ*R)^dw ∧
      (2*δ*R)^dw ≤ (ε*R)^dw - (δ*R)^dw ∧
      (ε*R)^dw ≤ θ*(R/4)^dw := by
  have hRp : 0 < R^dw := Real.rpow_pos_of_pos hR _
  have hlo : 0 < (ε^dw - δ^dw)*R^dw := mul_pos hgap hRp
  have hmid := mul_le_mul_of_nonneg_right hnear hRp.le
  have hhi := mul_le_mul_of_nonneg_right htime hRp.le
  rw [Real.mul_rpow hε.le hR.le, Real.mul_rpow hδ.le hR.le,
    Real.mul_rpow (mul_pos (by norm_num) hδ).le hR.le,
    Real.div_rpow hR.le (by norm_num)]
  have he : (1/4:ℝ)^dw = 1/(4:ℝ)^dw := by
    rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num), Real.one_rpow]
  rw [he] at hhi
  constructor
  · nlinarith [hlo]
  constructor
  · nlinarith [hmid]
  · convert hhi using 1; ring

section Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- The central endpoints lie in the half-radius killed ball, have a quarter-radius
boundary gap, and are close enough for the genuine variable-time LLE. -/
theorem point_conditions (dw δ R h : ℝ) (hdw : 0 ≤ dw) (hR : 0 < R)
    (hδ1 : δ < 1/4) (hnear : (2*δ*R)^dw ≤ h)
    (x v z : X) (hx : dist x z ≤ δ*R) (hv : dist v z ≤ δ*R) :
    dist x z < R/2 ∧ R/4 ≤ R/2 - dist v z ∧ dist x v^dw ≤ h := by
  have hsmall : δ*R < R/4 := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  have hdist : dist x v ≤ 2*δ*R := by
    have ht := dist_triangle x z v
    rw [dist_comm z v] at ht
    linarith
  exact (Real.rpow_le_rpow dist_nonneg hdist hdw).trans hnear

end Metric
end BCCK.CylinderGeometry
