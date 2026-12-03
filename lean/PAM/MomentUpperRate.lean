module

public import PAM.FiniteMomentExponent
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Extended logarithmic upper rates, including zero and infinite moments -/
@[expose] public section
open Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace PAM.MomentUpperRate

/-- The literal upper logarithmic rate; log zero is minus infinity. -/
def upperRate (M : ℝ≥0 → ℝ≥0∞) : EReal :=
  limsup (fun t ↦ ENNReal.log (M t) / ((t : ℝ) : EReal)) atTop

/-- A finite uniform exponential envelope bounds the literal limsup.
No positivity, finite-limit or exponent-existence hypothesis is imposed on M. -/
theorem le_of_exp_bound (M : ℝ≥0 → ℝ≥0∞) (K c : ℝ) (hK : 0 ≤ K)
    (hb : ∀ t, M t ≤ ENNReal.ofReal (K * Real.exp (c * t))) : upperRate M ≤ (c : EReal) := by
  have hA : 0 < K + 1 := by linarith
  have ht : Tendsto (fun t : ℝ≥0 ↦ Real.log (K + 1) / (t : ℝ) + c) atTop (𝓝 c) := by
    have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    simpa using (tendsto_const_nhds.div_atTop hcoe).add_const c
  have hte := continuous_coe_real_ereal.continuousAt.tendsto.comp ht
  have hle : ∀ᶠ t : ℝ≥0 in atTop, ENNReal.log (M t) / ((t : ℝ) : EReal) ≤
      ((Real.log (K + 1) / (t : ℝ) + c : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht0
    have htpos : 0 < (t : ℝ) := ht0
    have he : M t ≤ ENNReal.ofReal ((K + 1) * Real.exp (c * t)) :=
      (hb t).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
    have hl := ENNReal.log_le_log he
    rw [ENNReal.log_ofReal_of_pos (mul_pos hA (Real.exp_pos _)),
      Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    have hd := EReal.div_le_div_right_of_nonneg
      (EReal.coe_le_coe (le_of_lt htpos)) hl
    rw [← EReal.coe_div] at hd
    convert hd using 1
    congr 1
    field_simp
  exact (limsup_le_limsup hle).trans_eq hte.limsup_eq

/-- The literal lower logarithmic rate. -/
def lowerRate (M : ℝ≥0 → ℝ≥0∞) : EReal :=
  liminf (fun t ↦ ENNReal.log (M t) / ((t : ℝ) : EReal)) atTop

/-- A strictly positive constant lower envelope forces a nonnegative lower rate. -/
theorem lowerRate_nonneg (M : ℝ≥0 → ℝ≥0∞) (K : ℝ) (hK : 0 < K)
    (hb : ∀ t, ENNReal.ofReal K ≤ M t) : 0 ≤ lowerRate M := by
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have ht : Tendsto (fun t : ℝ≥0 ↦ ((Real.log K / (t : ℝ) : ℝ) : EReal)) atTop (𝓝 0) := by
    exact_mod_cast continuous_coe_real_ereal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hcoe)
  have hle : ∀ᶠ t : ℝ≥0 in atTop, ((Real.log K / (t : ℝ) : ℝ) : EReal) ≤
      ENNReal.log (M t) / ((t : ℝ) : EReal) := by
    filter_upwards [] with t
    have h := ENNReal.log_le_log (hb t)
    rw [ENNReal.log_ofReal_of_pos hK] at h
    rw [EReal.coe_div]
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_le_coe t.coe_nonneg) h
  exact ht.liminf_eq ▸ liminf_le_liminf hle

/-- Ordered moment functions have ordered logarithmic upper rates. -/
theorem upperRate_mono {M N : ℝ≥0 → ℝ≥0∞} (h : ∀ t, M t ≤ N t) : upperRate M ≤ upperRate N := by
  exact limsup_le_limsup (Filter.Eventually.of_forall (fun t ↦ EReal.div_le_div_right_of_nonneg
    (EReal.coe_le_coe t.coe_nonneg) (ENNReal.log_le_log (h t))))

/-- The lower rate of a dominated moment function never exceeds the upper rate. -/
theorem lowerRate_le_upperRate {M N : ℝ≥0 → ℝ≥0∞} (h : ∀ t, M t ≤ N t) : lowerRate M ≤ upperRate N := by
  apply (show lowerRate M ≤ lowerRate N from ?_).trans (liminf_le_limsup)
  exact liminf_le_liminf (Filter.Eventually.of_forall (fun t ↦ EReal.div_le_div_right_of_nonneg
    (EReal.coe_le_coe t.coe_nonneg) (ENNReal.log_le_log (h t))))

/-- A previously constructed real logarithmic exponent identifies the extended upper rate. -/
theorem upperRate_of_hasExponent {M : ℝ≥0 → ℝ} {ℓ : ℝ}
    (h : FiniteMomentExponent.HasExponent M ℓ) : upperRate (fun t ↦ ENNReal.ofReal (M t)) = (ℓ : EReal) := by
  have ht := continuous_coe_real_ereal.continuousAt.tendsto.comp h.tendsto
  have hc : Tendsto (fun t : ℝ≥0 ↦ ENNReal.log (ENNReal.ofReal (M t)) / ((t : ℝ) : EReal))
      atTop (𝓝 (ℓ : EReal)) := by
    apply ht.congr'
    filter_upwards [h.positive] with t htpos
    dsimp only [Function.comp_apply]
    rw [ENNReal.log_ofReal_of_pos htpos, EReal.coe_div]
  exact hc.limsup_eq

end PAM.MomentUpperRate
