module
public import BCCK.WhiteMildMean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Zero first logarithmic growth rate for every original nonzero nonnegative initial class -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.HeatInitialRate

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hm : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
    (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hl : ∀ t > 0, ∀ x y,
      c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
    (hu : ∀ t > 0, ∀ x y,
      p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
    (f : X → ℝ) (hb : MemLp f ⊤ μ) (hn : 0 ≤ᵐ[μ] f) (hne : ¬ f =ᵐ[μ] 0)

include hne in
omit [BorelSpace X] in
private theorem exists_local_nonzero (x : X) :
    ∃ n : ℕ, ¬ (Metric.ball x (n+1 : ℝ)).indicator f =ᵐ[μ] 0 := by
  by_contra! hz
  apply hne
  rw [Filter.EventuallyEq]
  filter_upwards [ae_all_iff.mpr hz] with y hy
  obtain ⟨n,hn⟩ := exists_nat_gt (dist y x)
  have hB : y ∈ Metric.ball x (n+1 : ℝ) := Metric.mem_ball.mpr (by linarith)
  simpa only [indicator_of_mem hB,Pi.zero_apply] using hy n

include hm hdw hc hC hl hu hb hn hne in
/-- A genuine heat-average lower bound uniform for all t ≥ 1 at every fixed point. -/
theorem polynomial_lower (x : X) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ≥ 1, L*t^(-r) ≤ HeatInitialProfile.value μ p f t x := by
  obtain ⟨n,hnz⟩ := exists_local_nonzero μ f hne x
  let E := Metric.ball x (n+1 : ℝ)
  let g := E.indicator f
  have hgp : MemLp g ⊤ μ := hb.indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hg₀ : 0 ≤ᵐ[μ] g := hn.mono (fun y hy ↦ Set.indicator_nonneg (fun _ _ ↦ hy) y)
  have hpos (t : ℝ) (ht : 0 < t) (a b : X) : 0 < p t a b :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).trans_le (hl t ht a b)
  let M := HeatInitialProfile.value μ p g 1 x
  have hM : 0 < M := WhiteMildMean.heat_mean_pos μ p hm hpos g hgp hg₀ hnz 1 zero_lt_one x
  let R : ℝ := n+1
  let k := c*Real.exp (-(C*(R^dw)^(1/(dw-1))))/C
  have hk : 0 < k := div_pos (mul_pos hc (Real.exp_pos _)) hC
  have hR : 0 ≤ R := by positivity
  refine ⟨k*M,mul_pos hk hM,?_⟩
  intro t ht
  have ht0 := zero_lt_one.trans_le ht
  have hbound (y : X) (hy : y ∈ E) : k * t^(-r) * p 1 x y ≤ p t x y := by
    have hd : dist x y ≤ R := by
      have hdy := Metric.mem_ball.mp hy
      rw [dist_comm] at hdy
      exact hdy.le
    have hq : 0 ≤ 1/(dw-1) := by positivity
    have hle : (dist x y^dw/t)^(1/(dw-1)) ≤ (R^dw)^(1/(dw-1)) := by
      apply Real.rpow_le_rpow (by positivity) _ hq
      exact (div_le_self (by positivity) ht).trans
        (Real.rpow_le_rpow dist_nonneg hd (by linarith))
    have he := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hle hC.le))
    have hh := mul_le_mul_of_nonneg_left he
      (mul_nonneg hc.le (Real.rpow_nonneg ht0.le (-r)))
    have hb1 : p 1 x y ≤ C := by
      have hh := SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le hu
        1 zero_lt_one x y
      simpa only [Real.one_rpow,mul_one] using hh
    calc
      k*t^(-r)*p 1 x y ≤ k*t^(-r)*C :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = c*t^(-r)*Real.exp (-(C*(R^dw)^(1/(dw-1)))) := by
        dsimp only [k]
        field_simp
      _ ≤ p t x y := hh.trans (hl t ht0 x y)
  have hint := integral_mono_ae
    ((HeatInitialProfile.integrable μ p hm g hgp 1 zero_lt_one x).const_mul (k*t^(-r)))
    (HeatInitialProfile.integrable μ p hm f hb t ht0 x) (by
      filter_upwards [hn] with y hy
      by_cases hE : y ∈ E
      · rw [show g y = f y by exact indicator_of_mem hE _,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound y hE) hy
      · rw [show g y = 0 by exact indicator_of_notMem hE _,mul_zero,mul_zero]
        exact mul_nonneg (hpos t ht0 x y).le hy)
  rw [integral_const_mul] at hint
  change (k*M)*t^(-r) ≤ HeatInitialProfile.value μ p f t x
  rw [HeatInitialProfile.value,ite_eq_left ht0,HeatSpatialSmoothing.average]
  rw [show k*M*t^(-r) = (k*t^(-r))*M by ring]
  have he : M = ∫ y, p 1 x y * g y ∂μ := by
    dsimp only [M,HeatInitialProfile.value]
    rw [ite_eq_left (zero_lt_one : (0 : ℝ) < 1)]
    rfl
  rwa [he]

include hm hdw hc hC hl hu hb hn hne in
/-- The heat evolution of any original nonzero bounded nonnegative class has zero log rate. -/
theorem tendsto (x : X) :
    Tendsto (fun t ↦ Real.log (HeatInitialProfile.value μ p f t x)/t) atTop (𝓝 0) := by
  obtain ⟨L,hL,hlo⟩ := polynomial_lower μ p hm r dw c C hdw hc hC hl hu f hb hn hne x
  let U := max 1 (lpNorm f ⊤ μ)
  have hn' (t : ℝ) (ht : 0 < t) (a b : X) : 0 ≤ p t a b :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).le.trans (hl t ht a b)
  have hu (t : ℝ) (ht : 1 ≤ t) : HeatInitialProfile.value μ p f t x ≤ U :=
    (le_abs_self _).trans ((HeatInitialProfile.abs_value_le μ p hn' hm f hb t
      (zero_lt_one.trans_le ht) x).trans (le_max_right _ _))
  have hlow : Tendsto (fun t : ℝ ↦ (Real.log L-r*Real.log t)/t) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.log L/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul r
    simp only [mul_zero] at hl
    simpa only [sub_div,sub_zero,mul_div_assoc,id_eq] using h0.sub hl
  have hup : Tendsto (fun t : ℝ ↦ Real.log U/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h := Real.log_le_log (mul_pos hL (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)) (hlo t ht)
    rw [Real.log_mul hL.ne' (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _).ne',
      Real.log_rpow (zero_lt_one.trans_le ht),neg_mul,← sub_eq_add_neg] at h
    exact div_le_div_of_nonneg_right h (zero_le_one.trans ht)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right (Real.log_le_log
      ((mul_pos hL (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)).trans_le (hlo t ht))
      (hu t ht)) (zero_le_one.trans ht)
end BCCK.HeatInitialRate
