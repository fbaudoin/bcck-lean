module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith

/-! # Finite logarithmic exponents and exact multiplicative comparisons

Finite exponents concern eventually positive moments. This explicitly excludes the zero
profile, whose logarithmic rate is minus infinity under the manuscript's convention log 0 = -∞.
The existence of these finite limits is a hypothesis, not a conclusion of this module.
-/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace PAM.FiniteMomentExponent

/-- A finite logarithmic moment exponent, with its eventual positive logarithm domain explicit. -/
structure HasExponent (M : ℝ≥0 → ℝ) (ℓ : ℝ) : Prop where
  positive : ∀ᶠ t in atTop, 0 < M t
  tendsto : Tendsto (fun t ↦ Real.log (M t) / (t : ℝ)) atTop (𝓝 ℓ)

/-- Actual multiplicative comparisons pass to finite logarithmic limits with no loss in constant. -/
theorem comparison {M₁ M₂ : ℝ≥0 → ℝ} {ℓ₁ ℓ₂ c : ℝ}
    (h₁ : HasExponent M₁ ℓ₁) (h₂ : HasExponent M₂ ℓ₂)
    (hb : ∀ t, M₁ t ≤ M₂ t ∧ M₂ t ≤ Real.exp (c * t) * M₁ t) :
    0 ≤ ℓ₂ - ℓ₁ ∧ ℓ₂ - ℓ₁ ≤ c := by
  have hlog : ∀ᶠ t : ℝ≥0 in atTop,
      Real.log (M₁ t) / (t : ℝ) ≤ Real.log (M₂ t) / (t : ℝ) ∧
      Real.log (M₂ t) / (t : ℝ) ≤ c + Real.log (M₁ t) / (t : ℝ) := by
    filter_upwards [h₁.positive, eventually_gt_atTop (0 : ℝ≥0)] with t ht ht0
    have htR : 0 < (t : ℝ) := ht0
    have ht₂ : 0 < M₂ t := ht.trans_le (hb t).1
    refine ⟨div_le_div_of_nonneg_right (Real.log_le_log ht (hb t).1) htR.le, ?_⟩
    have h := Real.log_le_log ht₂ (hb t).2
    rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp] at h
    calc
      _ ≤ (c * t + Real.log (M₁ t)) / (t : ℝ) := div_le_div_of_nonneg_right h htR.le
      _ = _ := by rw [add_div, mul_div_cancel_right₀ _ htR.ne']
  have hlo := le_of_tendsto_of_tendsto h₁.tendsto h₂.tendsto (hlog.mono (fun _ h ↦ h.1))
  have hup := le_of_tendsto_of_tendsto h₂.tendsto (tendsto_const_nhds.add h₁.tendsto)
    (hlog.mono (fun _ h ↦ h.2))
  constructor <;> linarith

/-- A family with a squared-parameter increment bound has nondecreasing, Lipschitz finite rates. -/
theorem monotone_lipschitz {M : ℝ≥0 → ℝ≥0 → ℝ} {ℓ : ℝ≥0 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hℓ : ∀ b, HasExponent (M b) (ℓ b))
    (hb : ∀ b₁ b₂ : ℝ≥0, b₁ ≤ b₂ → ∀ t,
      M b₁ t ≤ M b₂ t ∧ M b₂ t ≤ Real.exp (K * (b₂ - b₁ : ℝ) * t) * M b₁ t) :
    Monotone ℓ ∧ LipschitzWith K.toNNReal ℓ := by
  have hc (b₁ b₂ : ℝ≥0) (hle : b₁ ≤ b₂) :
      0 ≤ ℓ b₂ - ℓ b₁ ∧ ℓ b₂ - ℓ b₁ ≤ K * (b₂ - b₁ : ℝ) :=
    comparison (hℓ b₁) (hℓ b₂) (hb b₁ b₂ hle)
  refine ⟨fun b₁ b₂ hle ↦ sub_nonneg.mp (hc b₁ b₂ hle).1, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro b₁ b₂
  rw [Real.coe_toNNReal K hK, Real.dist_eq, NNReal.dist_eq]
  rcases le_total b₁ b₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp (hc b₁ b₂ hle).1)),
      abs_of_nonpos (sub_nonpos.mpr (show (b₁ : ℝ) ≤ b₂ from hle)), neg_sub, neg_sub]
    exact (hc b₁ b₂ hle).2
  · rw [abs_of_nonneg (hc b₂ b₁ hle).1,
      abs_of_nonneg (sub_nonneg.mpr (show (b₂ : ℝ) ≤ b₁ from hle))]
    exact (hc b₂ b₁ hle).2

end PAM.FiniteMomentExponent
