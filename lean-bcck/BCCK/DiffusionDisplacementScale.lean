module

public import BCCK.DiffusionTailBound

/-! # Typical one-time displacement under the original starting laws -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DiffusionDisplacementScale

private theorem scaled_rpow {a t w q : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (a * t ^ (1 / w)) ^ q = a ^ q * t ^ (q / w) := by
  rw [Real.mul_rpow ha (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  congr 2
  ring

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Ω] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)

/-- The all-scale upper ball volume and uniform heat bound control the mass near the start. -/
theorem small_ball (dh dw V C : ℝ) (hV : 0 < V) (hC : 0 < C)
    (hv : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (V * R ^ dh))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-(dh / dw)))
    (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : 0 < t) (x : X) :
    (d.law x).real {ω | dist (d.path t.toNNReal ω) x < a * t ^ (1 / dw)} ≤
      C * V * a ^ dh := by
  let R := a * t ^ (1 / dw)
  have hR : 0 < R := mul_pos ha (Real.rpow_pos_of_pos ht _)
  have hmeasure := hv x R hR
  have hreal : μ.real (Metric.ball x R) ≤ V * R ^ dh :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have he : {ω | dist (d.path t.toNNReal ω) x < R} =
      d.path t.toNNReal ⁻¹' Metric.ball x R := rfl
  change (d.law x).real {ω | dist (d.path t.toNNReal ω) x < R} ≤ _
  rw [he, d.density t.toNNReal (Real.toNNReal_pos.mpr ht) x _ measurableSet_ball,
    Real.coe_toNNReal t ht.le]
  calc
    _ ≤ ‖∫ y in Metric.ball x R, p t x y ∂μ‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ C * t ^ (-(dh / dw)) * μ.real (Metric.ball x R) :=
      norm_setIntegral_le_of_norm_le_const (hmeasure.trans_lt ENNReal.ofReal_lt_top) (by
        intro y _
        rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
        exact hu t ht x y)
    _ ≤ C * t ^ (-(dh / dw)) * (V * R ^ dh) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = C * V * a ^ dh := by
      rw [show R ^ dh = a ^ dh * t ^ (dh / dw) from scaled_rpow ha.le ht]
      calc
        _ = C * V * a ^ dh * (t ^ (-(dh / dw)) * t ^ (dh / dw)) := by ring
        _ = _ := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Any prescribed error in (0,1) can be achieved by structural inner and outer
multipliers, uniformly in the starting point and at every positive real time. -/
theorem quantile (dh dw V c C : ℝ)
    (hdh : 0 < dh) (hdw : 1 < dw) (hV : 0 < V) (hc : 0 < c) (hC : 0 < C)
    (hv : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (V * R ^ dh))
    (hl : ∀ t > 0, ∀ x y, c * t ^ (-(dh / dw)) *
      Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-(dh / dw)) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ x : X, ∀ t > (0 : ℝ),
      (d.law x).real {ω | dist (d.path t.toNNReal ω) x < a * t ^ (1 / dw)} ≤ ε / 2 ∧
      (d.law x).real {ω | b * t ^ (1 / dw) ≤ dist (d.path t.toNNReal ω) x} ≤ ε / 2 ∧
      1 - ε ≤ (d.law x).real {ω | a * t ^ (1 / dw) ≤ dist (d.path t.toNNReal ω) x ∧
        dist (d.path t.toNNReal ω) x < b * t ^ (1 / dw)} := by
  let u := ε / (2 * (C * V + 1))
  have hu0 : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  let a := u ^ (1 / dh)
  have ha : 0 < a := Real.rpow_pos_of_pos hu0 _
  have ha1 : a < 1 := Real.rpow_lt_one hu0.le hu1 (one_div_pos.mpr hdh)
  have hq : 0 < dw / (dw - 1) := div_pos (by linarith) (by linarith)
  let A := HeatTailDilation.prefactor (dh / dw) (1 / (dw - 1)) c C
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop hq).const_mul_atTop (half_pos hc))).const_mul A
  have he' : ∀ᶠ b : ℝ in atTop,
      A * Real.exp (-((c / 2) * b ^ (dw / (dw - 1)))) < ε / 2 :=
    (tendsto_order.mp (by simpa only [mul_zero, Function.comp_apply] using he)).2 _ (half_pos hε)
  obtain ⟨B, hB⟩ := eventually_atTop.mp he'
  let b := max 2 B
  have hb : 1 < b := (show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  refine ⟨a, b, ha, ha1, hb, ?_⟩
  intro x t ht
  have hn (s : ℝ) (hs : 0 < s) (y z : X) : 0 ≤ p s y z :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hs _)) (Real.exp_pos _)).le.trans (hl s hs y z)
  have hsmall := small_ball μ p d dh dw V C hV hC hv hn
    (SubGaussianKernelBounds.uniform_upper p (dh / dw) dw c C hc.le hC.le hu) a ha t ht x
  have hsmall' : C * V * a ^ dh ≤ ε / 2 := by
    rw [show a ^ dh = u from by
      dsimp [a]
      rw [← Real.rpow_mul hu0.le, one_div_mul_cancel hdh.ne', Real.rpow_one]]
    apply (mul_le_mul_of_nonneg_right (show C * V ≤ C * V + 1 by linarith) hu0.le).trans
    dsimp [u]
    have hne : C * V + 1 ≠ 0 := by positivity
    field_simp
    rfl
  have hmass (s : ℝ) (hs : 0 < s) (y : X) : ∫ z, p s y z ∂μ = 1 := by
    let _ : IsProbabilityMeasure (d.law y) := d.probability y
    simpa only [Real.coe_toNNReal s hs.le] using
      HeatTransitionExpectation.row_mass μ (d.law y) (d.path s.toNNReal)
        (p (s.toNNReal : ℝ)) y (d.density s.toNNReal (Real.toNNReal_pos.mpr hs) y)
  have hR : 0 < b * t ^ (1 / dw) := mul_pos (zero_lt_one.trans hb) (Real.rpow_pos_of_pos ht _)
  have hlarge := DiffusionTailBound.bound μ p d (dh / dw) dw c C hdw hc hC hl hu hmass
    t.toNNReal (Real.toNNReal_pos.mpr ht) x _ hR
  rw [Real.coe_toNNReal t ht.le, scaled_rpow (zero_lt_one.trans hb).le ht,
    div_self (show dw ≠ 0 by linarith), Real.rpow_one, mul_div_cancel_right₀ _ ht.ne',
    ← Real.rpow_mul (zero_lt_one.trans hb).le,
    mul_one_div] at hlarge
  have hlarge' := hlarge.trans (hB b (le_max_right _ _)).le
  have hsmall'' := hsmall.trans hsmall'
  refine ⟨hsmall'', hlarge', ?_⟩
  let S := {ω | dist (d.path t.toNNReal ω) x < a * t ^ (1 / dw)}
  let T := {ω | b * t ^ (1 / dw) ≤ dist (d.path t.toNNReal ω) x}
  have hS : MeasurableSet S := measurableSet_ball.preimage (d.measurable_path _)
  have hT : MeasurableSet T := by
    have hT' : T = (d.path t.toNNReal ⁻¹' Metric.ball x (b * t ^ (1 / dw)))ᶜ := by
      ext ω
      simp [T, Metric.mem_ball, not_lt]
    rw [hT']
    exact (measurableSet_ball.preimage (d.measurable_path _)).compl
  have hST : (S ∪ T)ᶜ = {ω | a * t ^ (1 / dw) ≤ dist (d.path t.toNNReal ω) x ∧
      dist (d.path t.toNNReal ω) x < b * t ^ (1 / dw)} := by
    ext ω
    simp [S, T, not_lt, not_le]
  let _ : IsProbabilityMeasure (d.law x) := d.probability x
  rw [← hST, measureReal_compl (hS.union hT), probReal_univ]
  have hsum := measureReal_union_le (μ := d.law x) S T
  change (d.law x).real S ≤ ε / 2 at hsmall''
  change (d.law x).real T ≤ ε / 2 at hlarge'
  linarith

end BCCK.DiffusionDisplacementScale
