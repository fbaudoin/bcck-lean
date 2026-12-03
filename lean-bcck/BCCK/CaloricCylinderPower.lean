module
public import BCCK.ParabolicHarnackCylinders
public import BCCK.OscillationHolder

/-! # From Harnack oscillation contraction to the interior cylinder power modulus -/

@[expose] public section
open Filter MeasureTheory Set
noncomputable section

namespace BCCK.CaloricCylinderPower
open CaloricWindowBounds ParabolicHarnackCylinders

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) (dw : ℝ) (hdw : 0 < dw)

include hdw in
theorem backward_mono (t : ℝ) (x : X) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    backward μ dw t x a ≤ backward μ dw t x b := by
  apply CaloricWindowBounds.mono μ
  · exact Ioo_subset_Ioo_left (sub_le_sub_left (Real.rpow_le_rpow ha hab hdw.le) _)
  · exact Metric.ball_subset_ball hab

include hdw in
omit [MeasurableSpace X] in
theorem restrict_backward (cal : CaloricFamily X) (t : ℝ) (x : X) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {u : ℝ × X → ℝ}
    (hu : cal.caloric (Ioo (t-b^dw) t) (Metric.ball x b) u) :
    cal.caloric (Ioo (t-a^dw) t) (Metric.ball x a) u :=
  cal.restrict (Ioo_subset_Ioo_left (sub_le_sub_left (Real.rpow_le_rpow ha hab hdw.le) _))
    (Metric.ball_subset_ball hab) hu

variable [OpensMeasurableSpace X] [μ.IsOpenPosMeasure]

include hdw in
/-- For every radius below a fixed backward cylinder, the essential
oscillation has the source power law with structural exponent and prefactor. -/
theorem power_modulus (H : Parameters) (cal : CaloricFamily X) (hH : WeakHarnack μ cal H dw) :
    ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ t x R, 0 < R → ∀ u : ℝ × X → ℝ,
      cal.caloric (Ioo (t-R^dw) t) (Metric.ball x R) u →
      Bounded (backward μ dw t x R) u → ∀ r > 0, r ≤ R →
      osc (backward μ dw t x r) u ≤ C * osc (backward μ dw t x R) u * (r/R)^η := by
  obtain ⟨δ,θ,hδ,hδ₁,hθ,hθ₁,hstep⟩ := oscillation μ H dw hdw cal hH
  obtain ⟨η,C,hη,hη₁,hC,hmod⟩ := OscillationHolder.exists_modulus δ θ hδ hδ₁ hθ hθ₁
  refine ⟨η,C,hη,hη₁,hC,?_⟩
  intro t x R hR u hu huB r hr hrR
  let F := backward μ dw t x R
  let ω : ℝ → ℝ := fun a ↦ if 0 < a then osc (backward μ dw t x (min a R)) u else 0
  let : NeBot F := backward_neBot μ dw t x hR
  have hR' (n : ℕ) : δ^n * R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hδ.le hδ₁.le)
  have hb {a : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) : Bounded (backward μ dw t x a) u :=
    bounded_mono (backward_mono μ dw hdw t x ha haR) huB
  have hω : Monotone ω := by
    intro a b hab
    by_cases ha : 0 < a
    · have hb' : 0 < b := ha.trans_le hab
      rw [show ω a = osc (backward μ dw t x (min a R)) u from ite_eq_left ha,
        show ω b = osc (backward μ dw t x (min b R)) u from ite_eq_left hb']
      have hmin := lt_min ha hR
      have hm := backward_mono μ dw hdw t x hmin.le (min_le_min_right R hab)
      let : NeBot (backward μ dw t x (min a R)) := backward_neBot μ dw t x hmin
      exact osc_le_of_interval ((bounds_ae (hb (lt_min hb' hR).le (min_le_right _ _))).filter_mono hm)
    · rw [show ω a = 0 from ite_eq_right ha]
      by_cases hb' : 0 < b
      · rw [show ω b = osc (backward μ dw t x (min b R)) u from ite_eq_left hb']
        let : NeBot (backward μ dw t x (min b R)) := backward_neBot μ dw t x (lt_min hb' hR)
        exact osc_nonneg (hb (lt_min hb' hR).le (min_le_right _ _))
      · rw [show ω b = 0 from ite_eq_right hb']
  have hωR : ω R = osc F u := by simp [ω, hR, F]
  have hωr : ω r = osc (backward μ dw t x r) u := by simp [ω, hr, hrR]
  rw [← hωr]
  apply hmod ω hω R hR (osc F u) (osc_nonneg huB) hωR.le _ r hr hrR
  intro n
  have hn : 0 < δ^n * R := mul_pos (pow_pos hδ _) hR
  have hn' : 0 < δ^(n+1) * R := mul_pos (pow_pos hδ _) hR
  have hsub := restrict_backward dw hdw cal t x hn.le (hR' n) hu
  have hh := hstep t x (δ^n*R) hn u hsub (hb hn.le (hR' n))
  simp only [ω, ite_eq_left hn, ite_eq_left hn', min_eq_left (hR' n), min_eq_left (hR' (n+1))]
  rwa [show δ^(n+1)*R = δ*(δ^n*R) by ring]

end BCCK.CaloricCylinderPower
