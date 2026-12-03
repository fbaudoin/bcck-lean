module
public import BCCK.HeatExponentialEnergy

/-! # The half-time recurrence yields the original weighted supremum inequality -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalWeightedSupremum

def weight (r ρ t : ℝ) : ℝ := t^(2*r) * Real.exp (-ρ*t)

def weightedSup (r ρ : ℝ) (M : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : Ioi (0:ℝ), ENNReal.ofReal (weight r ρ t) * M t

private theorem weight_nonneg (r ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ weight r ρ t :=
  mul_nonneg (Real.rpow_nonneg ht _) (Real.exp_pos _).le

private theorem weight_lag_le (r ρ T u : ℝ) (hr : 0 ≤ r) (hT : 0 < T)
    (hu : u ∈ Ioc (0:ℝ) (T/2)) :
    weight r ρ T ≤ 2^(2*r)*Real.exp (-ρ*u)*weight r ρ (T-u) := by
  have hhalf : T ≤ 2*(T-u) := by linarith [hu.2]
  have hpos : 0 ≤ T-u := by linarith [hu.2]
  have hrpow : T^(2*r) ≤ (2:ℝ)^(2*r)*(T-u)^(2*r) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos]
    exact Real.rpow_le_rpow hT.le hhalf (by positivity)
  have he : Real.exp (-ρ*T) = Real.exp (-ρ*u)*Real.exp (-ρ*(T-u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold weight
  rw [he]
  exact (mul_le_mul_of_nonneg_right hrpow (by positivity)).trans_eq (by ring)

theorem damping_integral (a ρ : ℝ) (ha : -1 < a) (hρ : 0 < ρ) :
    (∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (u^a * Real.exp (-ρ*u))) =
      ENNReal.ofReal ((1/ρ)^(a+1) * Real.Gamma (a+1)) := by
  let f : ℝ → ℝ := fun u ↦ u^a * Real.exp (-ρ*u)
  let g : ℝ → ℝ := fun u ↦ Real.exp (-ρ*u) * PAM.VolterraPowerKernel.kernel a u
  have he : Set.EqOn g f (Ioi (0:ℝ)) := by
    intro u hu
    simp only [f,g,PAM.VolterraPowerKernel.kernel,indicator_of_mem hu,mul_comm]
  have hf : IntegrableOn f (Ioi (0:ℝ)) :=
    (PAM.VolterraPowerKernel.integrable_laplace a ρ ha hρ).congr_fun he measurableSet_Ioi
  have hnn : ∀ᵐ u ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ f u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg (show 0 ≤ u from le_of_lt hu) _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnn,
    ← setIntegral_congr_fun measurableSet_Ioi he]
  exact congrArg ENNReal.ofReal (PAM.VolterraPowerKernel.laplace_eq a ρ ha hρ)

/-- Weight the actual recurrence, then take the supremum over all positive times. -/
theorem weighted_sup_le (a r ρ c : ℝ) (ha : -1 < a) (hr : 0 ≤ r) (hρ : 0 < ρ)
    (hc : 0 ≤ c) (M N : ℝ → ℝ≥0∞)
    (hrec : ∀ T > 0, N T ≤ ENNReal.ofReal c *
      ∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (u^a)*M (T-u)) :
    weightedSup r ρ N ≤ ENNReal.ofReal (c*2^(2*r)*((1/ρ)^(a+1)*Real.Gamma (a+1))) *
      weightedSup r ρ M := by
  unfold weightedSup
  apply iSup_le
  intro T
  let W := ENNReal.ofReal (weight r ρ T)
  let S := weightedSup r ρ M
  let B := ENNReal.ofReal ((2:ℝ)^(2*r))
  let D := fun u : ℝ ↦ ENNReal.ofReal (u^a * Real.exp (-ρ*u))
  let J := Ioc (0:ℝ) ((T:ℝ)/2)
  have hmajor : ∀ u ∈ J, W* (ENNReal.ofReal (u^a)*M ((T:ℝ)-u)) ≤ B*(D u * S) := by
    intro u hu
    have hT : 0 < (T:ℝ) := T.property
    have hs : 0 < (T:ℝ)-u := by linarith [hu.2]
    have hW := ENNReal.ofReal_le_ofReal (weight_lag_le r ρ T u hr T.property hu)
    have hS : ENNReal.ofReal (weight r ρ ((T:ℝ)-u))*M ((T:ℝ)-u) ≤ S :=
      le_iSup (fun t : Ioi (0:ℝ) ↦ ENNReal.ofReal (weight r ρ t)*M t) ⟨_,hs⟩
    have hb : 0 ≤ (2:ℝ)^(2*r) := Real.rpow_nonneg (by norm_num) _
    have hd : 0 ≤ u^a := Real.rpow_nonneg (show 0 < u from hu.1).le _
    rw [ENNReal.ofReal_mul (mul_nonneg hb (Real.exp_pos _).le),ENNReal.ofReal_mul hb] at hW
    calc
      _ ≤ (B*ENNReal.ofReal (Real.exp (-ρ*u))*ENNReal.ofReal (weight r ρ ((T:ℝ)-u))) *
          (ENNReal.ofReal (u^a)*M ((T:ℝ)-u)) := mul_le_mul' hW le_rfl
      _ = B*(D u*(ENNReal.ofReal (weight r ρ ((T:ℝ)-u))*M ((T:ℝ)-u))) := by
        rw [show D u = ENNReal.ofReal (u^a)*ENNReal.ofReal (Real.exp (-ρ*u)) from ENNReal.ofReal_mul hd]
        ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hS)
  change W * N T ≤ _ * S
  calc
    _ ≤ W * (ENNReal.ofReal c * ∫⁻ u in J, ENNReal.ofReal (u^a)*M ((T:ℝ)-u)) :=
      mul_le_mul' le_rfl (hrec T T.property)
    _ = ENNReal.ofReal c * ∫⁻ u in J, W*(ENNReal.ofReal (u^a)*M ((T:ℝ)-u)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      dsimp only [W]
      ac_rfl
    _ ≤ ENNReal.ofReal c * ∫⁻ u in J, B*(D u*S) :=
      mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc hmajor)
    _ = ENNReal.ofReal c * B * (∫⁻ u in J, D u) * S := by
      have hD : Measurable D :=
        ((measurable_id.pow_const a).mul (Real.measurable_exp.comp (by fun_prop))).ennreal_ofReal
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_mul_const _ hD]
      dsimp only [B]
      ac_rfl
    _ ≤ ENNReal.ofReal c * B * (∫⁻ u in Ioi (0:ℝ), D u) * S :=
      mul_le_mul' (mul_le_mul' le_rfl (lintegral_mono_set Ioc_subset_Ioi_self)) le_rfl
    _ = _ := by
      rw [damping_integral a ρ ha hρ, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_mul (mul_nonneg hc (Real.rpow_nonneg (by norm_num) _))]

theorem weightedSup_le_of_damped (r ρ B : ℝ) (M : ℝ → ℝ≥0∞)
    (hM : ∀ t > 0, M t ≤ ENNReal.ofReal (B*t^(-(2*r))*Real.exp (ρ*t))) :
    weightedSup r ρ M ≤ ENNReal.ofReal B := by
  apply iSup_le
  intro t
  have ht : 0 < (t:ℝ) := t.property
  refine (mul_le_mul' le_rfl (hM t ht)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (weight_nonneg r ρ ht.le)]
  congr 1
  unfold weight
  rw [Real.rpow_neg ht.le, neg_mul, Real.exp_neg]
  have hp : (t:ℝ)^(2*r) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have he : Real.exp (ρ*t) ≠ 0 := (Real.exp_pos _).ne'
  calc
    _ = B * ((t:ℝ)^(2*r)*((t:ℝ)^(2*r))⁻¹) *
      (Real.exp (ρ*t)*(Real.exp (ρ*t))⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp,mul_inv_cancel₀ he,mul_one,mul_one]

theorem weightedSup_toReal (r ρ : ℝ) (M : ℝ → ℝ≥0∞) (hM : weightedSup r ρ M < ⊤) :
    (weightedSup r ρ M).toReal = ⨆ t : Ioi (0:ℝ), weight r ρ t * (M t).toReal := by
  unfold weightedSup at hM ⊢
  rw [ENNReal.toReal_iSup (fun t ↦ ((le_iSup
    (fun s : Ioi (0:ℝ) ↦ ENNReal.ofReal (weight r ρ s)*M s) t).trans_lt hM).ne)]
  congr 1
  funext t
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (weight_nonneg r ρ (le_of_lt t.property))]

/-- The original finite weighted supremum estimate, in ordinary real arithmetic. -/
theorem weighted_real_sup_le (a r ρ c : ℝ) (ha : -1 < a) (hr : 0 ≤ r) (hρ : 0 < ρ)
    (hc : 0 ≤ c) (M N : ℝ → ℝ≥0∞)
    (hM : weightedSup r ρ M < ⊤) (hN : weightedSup r ρ N < ⊤)
    (hrec : ∀ T > 0, N T ≤ ENNReal.ofReal c *
      ∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (u^a)*M (T-u)) :
    (⨆ T : Ioi (0:ℝ), weight r ρ T * (N T).toReal) ≤
      c*2^(2*r)*((1/ρ)^(a+1)*Real.Gamma (a+1)) *
        (⨆ s : Ioi (0:ℝ), weight r ρ s * (M s).toReal) := by
  rw [← weightedSup_toReal r ρ N hN,← weightedSup_toReal r ρ M hM]
  have hK : 0 ≤ c*2^(2*r)*((1/ρ)^(a+1)*Real.Gamma (a+1)) :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _))
      (mul_nonneg (Real.rpow_nonneg (one_div_pos.mpr hρ).le _)
        (Real.Gamma_pos_of_pos (by linarith)).le)
  have h := (ENNReal.toReal_le_toReal hN.ne
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM).ne).mpr
      (weighted_sup_le a r ρ c ha hr hρ hc M N hrec)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] using h

end BCCK.FundamentalWeightedSupremum
