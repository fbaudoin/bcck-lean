module
public import BCCK.ShiftedProfileRate

/-! # The exact continuous-time compact-profile to flat-profile logarithmic comparison -/

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace BCCK.CompactToFlatRate

private theorem log_const_div (c : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.log c / t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

private theorem log_id_div :
    Tendsto (fun t : ℝ ↦ Real.log t/t) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-- The source affine time change and square-root comparison preserve the logarithmic rate. -/
theorem sqrt_affine (a : ℝ → ℝ) (ℓ C k : ℝ) (hC : 0 < C)
    (hpos : ∀ᶠ t in atTop, 0 < a t)
    (ha : Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ Real.log (C*t^k*Real.sqrt (a (2*t-1)))/t) atTop (𝓝 ℓ) := by
  have h2 : Tendsto (fun t : ℝ ↦ 2*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr tendsto_id
  have hs : Tendsto (fun t : ℝ ↦ 2*t-1) atTop atTop :=
    (by simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right _ (-1:ℝ) h2)
  have hp : Tendsto (fun t : ℝ ↦ (2*t-1)/t/2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := (h1.const_sub 2).div_const 2
    norm_num only [sub_zero, div_self (show (2:ℝ) ≠ 0 by norm_num)] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  have hlog := ((ha.comp hs).mul hp)
  simp only [mul_one] at hlog
  have hk := log_id_div.const_mul k
  simp only [mul_zero] at hk
  have hr := ((log_const_div C).add hk).add hlog
  simp only [zero_add,add_zero] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),hs.eventually hpos] with t ht h
  have ht0 := zero_lt_one.trans ht
  have ht' : 0 < 2*t-1 := by linarith
  have hpw := Real.rpow_pos_of_pos ht0 k
  have hsqrt := Real.sqrt_pos.2 h
  dsimp only [Function.comp_apply]
  rw [Real.log_mul (mul_pos hC hpw).ne' hsqrt.ne',Real.log_mul hC.ne' hpw.ne',
    Real.log_rpow ht0,Real.log_sqrt h.le]
  have hn : t*2-1 ≠ 0 := by linarith
  field_simp [ht0.ne', ht'.ne',hn]

/-- A fixed positive factor in a moment does not change its logarithmic rate. -/
theorem const_mul (a : ℝ → ℝ) (ℓ C : ℝ) (hC : 0 < C)
    (hpos : ∀ᶠ t in atTop, 0 < a t)
    (ha : Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ Real.log (C*a t)/t) atTop (𝓝 ℓ) := by
  have h := (log_const_div C).add ha
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hpos] with t ht
  rw [Real.log_mul hC.ne' ht.ne',add_div]

/-- A fixed translation in calendar time does not change the logarithmic rate. -/
theorem translated (a : ℝ → ℝ) (ℓ L : ℝ)
    (ha : Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ Real.log (a (t+L))/t) atTop (𝓝 ℓ) := by
  have hshift : Tendsto (fun t : ℝ ↦ t+L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hzero : Tendsto (fun t : ℝ ↦ L/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht := hzero.const_add 1
  simp only [add_zero] at ht
  have h := (ha.comp hshift).mul ht
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hshift.eventually (eventually_gt_atTop (0 : ℝ))]
    with t ht hs
  dsimp only [Function.comp_apply] at hs ⊢
  field_simp [ht.ne',hs.ne']

/-- The paper's polynomially weighted shifted square root and exponentially small tail
give the same logarithmic rate for the actual flat profile. -/
theorem tendsto (a b : ℝ → ℝ) (ℓ c C E k q : ℝ)
    (hℓ : 0 ≤ ℓ) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E) (hq : 0 ≤ q)
    (hpos : ∀ᶠ t in atTop, 0 < a t)
    (ha : Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ))
    (hlo : ∀ᶠ t in atTop, c*a t ≤ b t)
    (hu : ∀ᶠ t in atTop, b t ≤ C*t^k*Real.sqrt (a (2*t-1))+E*Real.exp (-q*t)) :
    Tendsto (fun t ↦ Real.log (b t)/t) atTop (𝓝 ℓ) := by
  let F (t : ℝ) := C*t^k*Real.sqrt (a (2*t-1))
  let G (t : ℝ) := E*Real.exp (-q*t)
  have hF := sqrt_affine a ℓ C k hC hpos ha
  have hG : Tendsto (fun t ↦ Real.log (G t)/t) atTop (𝓝 (-q)) := by
    have h := (log_const_div E).add (tendsto_const_nhds (x := -q))
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [G]
    rw [Real.log_mul hE.ne' (Real.exp_pos _).ne',Real.log_exp,add_div,
      mul_div_cancel_right₀ _ ht.ne']
  have hs : Tendsto (fun t : ℝ ↦ 2*t-1) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right _ (-1:ℝ)
      ((tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr tendsto_id)
  have hFp : ∀ᶠ t in atTop, 0 < F t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),hs.eventually hpos] with t ht h
    exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos ht _)) (Real.sqrt_pos.2 h)
  have hGp (t : ℝ) : 0 < G t := mul_pos hE (Real.exp_pos _)
  have hMax : Tendsto (fun t ↦ Real.log (max (F t) (G t))/t) atTop (𝓝 ℓ) := by
    have H := hF.max hG
    rw [max_eq_left (show -q ≤ ℓ by linarith)] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ),hFp] with t ht hf
    change max (Real.log (F t)/t) (Real.log (G t)/t) = _
    by_cases h : F t ≤ G t
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
        (Real.log_le_log hf h) ht.le)]
    · have h' : G t ≤ F t := le_of_not_ge h
      rw [max_eq_left h',max_eq_left (div_le_div_of_nonneg_right
        (Real.log_le_log (hGp t) h') ht.le)]
  have hUpper := const_mul (fun t ↦ max (F t) (G t)) ℓ 2 (by norm_num)
    (Eventually.of_forall fun t ↦ (hGp t).trans_le (le_max_right _ _)) hMax
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (const_mul a ℓ c hc hpos ha) hUpper
  · filter_upwards [hlo,hpos,eventually_gt_atTop (0:ℝ)] with t h hp ht
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hc hp) h) ht.le
  · filter_upwards [hu,hlo,hpos,eventually_gt_atTop (0:ℝ)] with t h hl hp ht
    apply div_le_div_of_nonneg_right _ ht.le
    apply Real.log_le_log ((mul_pos hc hp).trans_le hl)
    have hB := add_le_add (le_max_left (F t) (G t)) (le_max_right (F t) (G t))
    change b t ≤ F t + G t at h
    exact h.trans (by rw [two_mul]; exact hB)
end BCCK.CompactToFlatRate
