module
public import BCCK.CaloricCylinderPower

/-! # Small backward cylinders containing pairs in the interior of a larger cylinder -/

@[expose] public section
open Set Filter
noncomputable section

namespace BCCK.CaloricInteriorGeometry

variable {X : Type*} [MetricSpace X]

/-- A backward cylinder with its radius measured in the original spatial metric. -/
structure Cylinder (X : Type*) where
  time : ℝ
  center : X
  radius : ℝ

def region (dw : ℝ) (D : Cylinder X) : Set (ℝ × X) :=
  Ioo (D.time-D.radius^dw) D.time ×ˢ Metric.ball D.center D.radius

theorem isOpen_region (dw : ℝ) (D : Cylinder X) : IsOpen (region dw D) :=
  isOpen_Ioo.prod Metric.isOpen_ball

/-- The distance combination in the caloric Hölder inequality. -/
def separation (dw : ℝ) (z w : ℝ × X) : ℝ :=
  |z.1-w.1|^(1/dw)+dist z.2 w.2

theorem separation_nonneg (dw : ℝ) (z w : ℝ × X) : 0 ≤ separation dw z w :=
  add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) dist_nonneg

theorem separation_eq_zero {dw : ℝ} {z w : ℝ × X}
    (h : separation dw z w = 0) : z = w := by
  have ht : |z.1-w.1|^(1/dw) = 0 :=
    (add_eq_zero_iff_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) dist_nonneg).mp h |>.1
  have hx : dist z.2 w.2 = 0 :=
    (add_eq_zero_iff_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) dist_nonneg).mp h |>.2
  have hz : |z.1-w.1| = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) (1/dw)).ne' ht
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp hz)) (dist_eq_zero.mp hx)

theorem region_mono (dw : ℝ) (hdw : 0 < dw) (t : ℝ) (x : X) {r R : ℝ}
    (hr : 0 ≤ r) (h : r ≤ R) : region dw ⟨t,x,r⟩ ⊆ region dw ⟨t,x,R⟩ :=
  Set.prod_mono (Ioo_subset_Ioo_left (sub_le_sub_left (Real.rpow_le_rpow hr h hdw.le) _))
    (Metric.ball_subset_ball h)

private theorem quarter_power (dw R : ℝ) (hdw : 1 ≤ dw) (hR : 0 < R) :
    (R/4)^dw ≤ R^dw/4 := by
  rw [Real.div_rpow hR.le (by norm_num)]
  refine div_le_div_of_nonneg_left (Real.rpow_nonneg hR.le _) (by norm_num) ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 4) hdw

/-- A cylinder of radius (R/4) centered at an interior space-time point
lies inside the original backward cylinder. -/
theorem inside (dw : ℝ) (hdw : 1 ≤ dw) (D : Cylinder X) (hR : 0 < D.radius)
    (z : ℝ × X) (hz : z ∈ region dw ⟨D.time,D.center,D.radius/4⟩) :
    region dw ⟨z.1,z.2,D.radius/4⟩ ⊆ region dw D := by
  intro w hw
  have hτ := quarter_power dw D.radius hdw hR
  have hτ₀ : 0 ≤ D.radius^dw := Real.rpow_nonneg hR.le _
  have hz₁ : D.time-(D.radius/4)^dw < z.1 ∧ z.1 < D.time := hz.1
  have hw₁ : z.1-(D.radius/4)^dw < w.1 ∧ w.1 < z.1 := hw.1
  have hzx : dist z.2 D.center < D.radius/4 := hz.2
  have hwz : dist w.2 z.2 < D.radius/4 := hw.2
  exact ⟨⟨by linarith [hz₁.1,hw₁.1],hw₁.2.trans hz₁.2⟩,
    (dist_triangle w.2 z.2 D.center).trans_lt (by linarith)⟩

/-- Two points of small parabolic separation sit together in a cylinder
with the specified radius. Its upper endpoint remains inside the original interior. -/
theorem pair_small (dw : ℝ) (hdw : 1 ≤ dw) (D : Cylinder X)
    (z w : ℝ × X) (hz : z ∈ region dw ⟨D.time,D.center,D.radius/4⟩)
    (hw : w ∈ region dw ⟨D.time,D.center,D.radius/4⟩)
    (r : ℝ) (hr : 0 < r) (hsep : separation dw z w < r) :
    ∃ t : ℝ, (t,z.2) ∈ region dw ⟨D.time,D.center,D.radius/4⟩ ∧
      z ∈ region dw ⟨t,z.2,r⟩ ∧ w ∈ region dw ⟨t,z.2,r⟩ := by
  have hdw' : 0 < dw := zero_lt_one.trans_le hdw
  have hdist : dist z.2 w.2 < r :=
    (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) (1/dw))).trans_lt hsep
  have habs : |z.1-w.1|^(1/dw) < r :=
    (le_add_of_nonneg_right dist_nonneg).trans_lt hsep
  have htime : |z.1-w.1| < r^dw := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) _) habs hdw'
    rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hdw'.ne', Real.rpow_one] at h
    exact h
  have hT := abs_lt.mp htime
  have htmax : max z.1 w.1 < min D.time (min z.1 w.1+r^dw) := by
    refine lt_min (max_lt hz.1.2 hw.1.2) (max_lt ?_ ?_)
    · rw [← min_add_add_right]
      exact lt_min (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hr _)) (by linarith [hT.2])
    · rw [← min_add_add_right]
      exact lt_min (by linarith [hT.1]) (lt_add_of_pos_right _ (Real.rpow_pos_of_pos hr _))
  obtain ⟨t, htl, htr⟩ := exists_between htmax
  have htD := htr.trans_le (min_le_left _ _)
  have htz := (le_max_left z.1 w.1).trans_lt htl
  have htw := (le_max_right z.1 w.1).trans_lt htl
  have htr' := htr.trans_le (min_le_right _ _)
  exact ⟨t, ⟨⟨hz.1.1.trans htz,htD⟩,hz.2⟩,
    ⟨⟨by linarith [htr',min_le_left z.1 w.1],htz⟩,Metric.mem_ball_self hr⟩,
    ⟨⟨by linarith [htr',min_le_right z.1 w.1],htw⟩,
      Metric.mem_ball.mpr (by simpa only [dist_comm] using hdist)⟩⟩

end BCCK.CaloricInteriorGeometry
