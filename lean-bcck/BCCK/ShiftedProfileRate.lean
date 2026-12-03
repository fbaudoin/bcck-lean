module
public import BCCK.TailSuperadditive

/-! # The exact shifted heat-profile logarithmic rate -/
@[expose] public section
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace BCCK.ShiftedProfileRate

variable (a : ℝ → ℝ) (L m c q C U : ℝ)
  (hL : 1 < L) (hm : 0 < m) (hc : 0 < c) (hq : 0 ≤ q) (hC : 0 < C)
  (hpoly : ∀ t > 1, c*t^(-q) ≤ a t)
  (hexp : ∀ t > 1, a t ≤ C*Real.exp (U*t))
  (hsm : ∀ s > 1, ∀ t > 1, m*a s*a t ≤ a (s+t+L-1))

include hL hm hc hq hC hpoly hexp hsm in
/-- The literal shifted source profile has an actual finite nonnegative logarithmic rate. -/
theorem exists_rate :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ) := by
  have ha (t : ℝ) (ht : 1 < t) : 0 < a t :=
    (mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _)).trans_le (hpoly t ht)
  have hp (t : ℝ) (ht : 1 < t) : Real.log c-q*Real.log t ≤ Real.log (a t) := by
    have ht0 := zero_lt_one.trans ht
    have h := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos ht0 _)) (hpoly t ht)
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos ht0 _).ne',Real.log_rpow ht0] at h
    linarith
  have hu (t : ℝ) (ht : 1 < t) : Real.log (a t) ≤ Real.log C+U*t := by
    have h := Real.log_le_log (ha t ht) (hexp t ht)
    rwa [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at h
  let F := fun t : ℝ ↦ Real.log m+Real.log (a (t-L+1))
  have haf : ∀ s t, L < s → L < t → F s+F t ≤ F (s+t) := by
    intro s t hs ht
    have hs' : 1 < s-L+1 := by linarith
    have ht' : 1 < t-L+1 := by linarith
    have h := Real.log_le_log (mul_pos (mul_pos hm (ha _ hs')) (ha _ ht'))
      (hsm _ hs' _ ht')
    rw [Real.log_mul (mul_pos hm (ha _ hs')).ne' (ha _ ht').ne',
      Real.log_mul hm.ne' (ha _ hs').ne'] at h
    have he : s-L+1+(t-L+1)+L-1 = s+t-L+1 := by ring
    rw [he] at h
    dsimp only [F]
    linarith
  have hUf : ∀ t > L, F t ≤ U*t+(Real.log m+Real.log C+U*(1-L)) := by
    intro t ht
    dsimp [F]
    linarith only [hu (t-L+1) (by linarith : 1<t-L+1)]
  have hloc : ∀ v w, L < v → v ≤ w → ∃ B : ℝ, ∀ t ∈ Icc v w, B ≤ F t := by
    intro v w hv _
    refine ⟨Real.log m+Real.log c-q*Real.log (w-L+1),?_⟩
    intro t ht
    have ht' : 1 < t-L+1 := by linarith only [ht.1,hv]
    have hh := Real.log_le_log (zero_lt_one.trans ht') (by linarith only [ht.2] : t-L+1 ≤ w-L+1)
    dsimp [F]
    linarith only [hp _ ht',mul_le_mul_of_nonneg_left hh hq]
  let ℓ := TailSuperadditive.rate F L
  have hf : Tendsto (fun t ↦ F t/t) atTop (𝓝 ℓ) :=
    TailSuperadditive.tendsto_rate F L haf hL.le _ U hUf hloc
  have hshift : Tendsto (fun t : ℝ ↦ t+(L-1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h0 : Tendsto (fun t : ℝ ↦ (L-1)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun t : ℝ ↦ 1+(L-1)/t) atTop (𝓝 1) := by
    simpa only [add_zero] using h0.const_add 1
  have hlogm : Tendsto (fun t : ℝ ↦ Real.log m/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl : Tendsto (fun t ↦ Real.log (a t)/t) atTop (𝓝 ℓ) := by
    have H := ((hf.comp hshift).mul h1).sub hlogm
    simp only [mul_one,sub_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have ht0 := zero_lt_one.trans ht
    have htL : 0 < t+(L-1) := by linarith
    have hsimp : t+(L-1)-L+1 = t := by ring
    dsimp [Function.comp_def]
    rw [show F (t+(L-1)) = Real.log m + Real.log (a t) by simp only [F,hsimp]]
    field_simp [ht0.ne',htL.ne']
    ring
  have hlog : Tendsto (fun t : ℝ ↦ Real.log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogc : Tendsto (fun t : ℝ ↦ Real.log c/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo := hlogc.sub (hlog.const_mul q)
  simp only [mul_zero,sub_zero] at hlo
  refine ⟨ℓ,le_of_tendsto_of_tendsto hlo hl ?_,hl⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hpos := zero_lt_one.trans ht
  rw [← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right (hp t ht) hpos.le

end BCCK.ShiftedProfileRate
