module

public import BCCK.HeatProfileMinorization
public import BCCK.PositiveTimeHeat

/-! # Conservative source heat rows at every starting point before path construction -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace BCCK.SourceHeatKernelMass

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [Measure.IsOpenPosMeasure μ]
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hm : ∀ t > 0, (fun x ↦ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ] fun _ ↦ 1)

local notation "η" => (1 / (dw - 1))
local notation "γ" => (dw * η)

include hc hl in
omit [MeasurableSpace X] [BorelSpace X] [Measure.IsOpenPosMeasure μ] in
theorem nonneg (t : ℝ) (ht : 0 < t) (x y : X) : 0 ≤ p t x y :=
  (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le).trans (hl t ht x y)

include hp hdw hc hC hl hu hm in
/-- At each positive time, every starting point has a neighborhood with
a common bounded integrable envelope supplied by a genuine later heat row. -/
theorem exists_envelope (t : ℝ) (ht : 0 < t) (x : X) :
    ∃ g : X → ℝ, Integrable g μ ∧ (∀ y, 0 ≤ g y) ∧ (∃ b : ℝ, ∀ y, g y ≤ b) ∧
      ∀ z ∈ Metric.ball x 1, ∀ y, p t z y ≤ g y := by
  have hη : 0 < η := one_div_pos.mpr (sub_pos.mpr hdw)
  have hγ : 1 ≤ γ := by
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ (sub_pos.mpr hdw)).mpr (by linarith)
  let a := C * 2^(γ-1)
  have htη := Real.rpow_pos_of_pos ht η
  obtain ⟨s, hs, hsη⟩ : ∃ s : ℝ, 1 < s ∧ a*t^η/c ≤ s^η := by
    exact ((eventually_gt_atTop (1:ℝ)).and
      ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop _))).exists
  have hs' := zero_lt_one.trans hs
  have hsη' := Real.rpow_pos_of_pos hs' η
  have hratio : a/s^η ≤ c/t^η := by
    apply (div_le_div_iff₀ hsη' htη).mpr
    exact ((div_le_iff₀ hc).mp hsη).trans_eq (mul_comm _ _)
  have hmm := hm s hs'
  obtain ⟨o, ho, hgood⟩ : ∃ o ∈ Metric.ball x 1, (∫⁻ y, ENNReal.ofReal (p s o y) ∂μ) = 1 := by
    have hn : μ (Metric.ball x 1) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr one_pos)).ne'
    exact Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_mono Measure.restrict_le_self hmm)
  let K := (C*t^(-r))/(c*s^(-r)) * Real.exp ((c/t^η)*2^γ)
  have hK : 0 ≤ K := by positivity
  have hbase : Integrable (p s o) μ := by
    have hmeas : Measurable (p s o) := by
      have hme : Measurable (fun y ↦ PositiveTimeHeat.zeroExtend p s o y) :=
        ((PositiveTimeHeat.continuous_slice p hp s hs').comp
          (continuous_const.prodMk continuous_id)).measurable
      simpa only [PositiveTimeHeat.zeroExtend_of_pos p hs'] using hme
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hEq : (fun y ↦ ‖p s o y‖ₑ) = fun y ↦ ENNReal.ofReal (p s o y) := by
      funext y
      rw [← ofReal_norm, Real.norm_of_nonneg (nonneg p r dw c C hc hl s hs' o y)]
    rw [hEq, hgood]
    exact ENNReal.one_lt_top
  refine ⟨fun y ↦ K*p s o y, hbase.const_mul K,
    fun y ↦ mul_nonneg hK (nonneg p r dw c C hc hl s hs' o y),
    ⟨K * (C * s^(-r)), fun y ↦ ?_⟩, ?_⟩
  · have hE : Real.exp (-(c * (dist o y ^ dw / s)^η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le
        (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) hs'.le) _)))
    exact mul_le_mul_of_nonneg_left
      ((hu s hs' o y).trans (mul_le_of_le_one_right (by positivity) hE)) hK
  · intro z hz y
    have hdist : dist o z ≤ 2 := by
      have h1 : dist o x < 1 := ho
      have h2 : dist z x < 1 := hz
      exact (dist_triangle_right o z x).trans (by linarith)
    have hscale := HeatProfileMinorization.dist_rpow_le o y z γ hγ
    have hn : 0 ≤ dist o z ^ γ + dist y z ^ γ :=
      add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)
    have hExp : C * (dist o y ^ dw / s)^η ≤
        c * (dist z y ^ dw / t)^η + (c / t^η) * 2^γ := by
      rw [HeatProfileMinorization.scale _ _ _ _ dist_nonneg hs',
        HeatProfileMinorization.scale _ _ _ _ dist_nonneg ht]
      calc
        _ = C*dist o y^γ/s^η := by ring
        _ ≤ C*(2^(γ-1)*(dist o z^γ + dist y z^γ))/s^η :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC.le) hsη'.le
        _ = (a/s^η)*(dist o z^γ + dist y z^γ) := by dsimp [a]; ring
        _ ≤ (c/t^η)*(dist o z^γ + dist y z^γ) := mul_le_mul_of_nonneg_right hratio hn
        _ ≤ (c/t^η)*(2^γ + dist y z^γ) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add_left (Real.rpow_le_rpow dist_nonneg hdist (zero_le_one.trans hγ)) _)
            (div_nonneg hc.le htη.le)
        _ = _ := by rw [dist_comm y z]; ring
    have hEn : - (c * (dist z y ^ dw / t)^η) ≤
        (c / t^η)*2^γ - C * (dist o y ^ dw / s)^η := by linarith only [hExp]
    calc
      _ ≤ C*t^(-r)*Real.exp (-(c*(dist z y ^ dw/t)^η)) := hu t ht z y
      _ ≤ C*t^(-r)*Real.exp ((c/t^η)*2^γ-C*(dist o y ^ dw / s)^η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEn) (by positivity)
      _ = K * (c*s^(-r)*Real.exp (-(C*(dist o y ^ dw/s)^η))) := by
        rw [sub_eq_add_neg, Real.exp_add]
        dsimp [K]
        field_simp [hc.ne', (Real.rpow_pos_of_pos hs' (-r)).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hl s hs' o y) hK

include hp hdw hc hC hl hu hm in
/-- The actual positive-time heat rows preserve unit mass at every point. -/
theorem mass (t : ℝ) (ht : 0 < t) (x : X) : ∫ y, p t x y ∂μ = 1 := by
  have hI (z : X) : Integrable (p t z) μ := by
    obtain ⟨g, hg, hgn, -, hb⟩ := exists_envelope μ p hp r dw c C hdw hc hC hl hu hm t ht z
    have hmeas : Measurable (p t z) := by
      have hme : Measurable (fun y ↦ PositiveTimeHeat.zeroExtend p t z y) :=
        ((PositiveTimeHeat.continuous_slice p hp t ht).comp
          (continuous_const.prodMk continuous_id)).measurable
      simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht] using hme
    refine hg.mono' hmeas.aestronglyMeasurable (ae_of_all μ (fun y ↦ ?_))
    rw [Real.norm_of_nonneg (nonneg p r dw c C hc hl t ht z y)]
    exact hb z (Metric.mem_ball_self one_pos) y
  have hcont : Continuous (fun z ↦ ∫ y, p t z y ∂μ) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨g, hg, hgn, -, hb⟩ := exists_envelope μ p hp r dw c C hdw hc hC hl hu hm t ht z
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall (fun w ↦ (hI w).aestronglyMeasurable)
    · filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
      exact ae_of_all μ (fun y ↦ by
        rw [Real.norm_of_nonneg (nonneg p r dw c C hc hl t ht w y)]
        exact hb w hw y)
    · exact hg
    · apply ae_of_all
      intro y
      have hc' : Continuous (fun w ↦ PositiveTimeHeat.zeroExtend p t w y) :=
        (PositiveTimeHeat.continuous_slice p hp t ht).comp
          (continuous_id.prodMk continuous_const)
      simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht] using (hc'.continuousAt (x := z)).tendsto
  have hae : (fun z ↦ ∫ y, p t z y ∂μ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hm t ht] with z hz
    have he := (ofReal_integral_eq_lintegral_ofReal (hI z)
      (ae_of_all μ (nonneg p r dw c C hc hl t ht z))).trans hz
    have hv := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_ofReal (integral_nonneg (nonneg p r dw c C hc hl t ht z)), ENNReal.toReal_one] at hv
    exact hv
  exact congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) x

end BCCK.SourceHeatKernelMass
