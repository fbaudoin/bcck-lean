module
public import BCCK.WhiteHeatProfileRate
public import BCCK.ColoredHeatProfileRate

/-! Real lower bounds for the original positive heat-profile moments. -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.SourceHeatProfileLowerArithmetic

theorem lower (a : ℝ → ℝ≥0∞) (r σ c q : ℝ) (hr : 0 ≤ r) (hσ : 0 < σ) (hc : 0 < c)
    (hq : 0 ≤ q) (hfin : ∀ t > 0, a t ≠ ⊤)
    (hdiag : ∀ t > 0, ENNReal.ofReal (c * (t + σ)^(-r))^q ≤ a t) :
    (∀ U > 0, ∃ L : ℝ, ∀ t ∈ Ioc (0 : ℝ) U, L ≤ Real.log (a t).toReal) ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t ≥ 1, c₁*t^(-(q*r)) ≤ (a t).toReal := by
  have hbound (t v : ℝ) (ht : 0 < t) (hv : t+σ ≤ v) :
      (c*v^(-r))^q ≤ (a t).toReal := by
    have hn : 0 ≤ c * v^(-r) := mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    have he := ENNReal.toReal_mono (hfin t ht) (hdiag t ht)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)) hq,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)) _)] at he
    exact (Real.rpow_le_rpow hn (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (add_pos ht hσ) hv (neg_nonpos.mpr hr)) hc.le) hq).trans he
  constructor
  · intro U hU
    refine ⟨Real.log ((c*(U+σ)^(-r))^q),fun t ht ↦ ?_⟩
    have hpos : 0 < (c*(U+σ)^(-r))^q :=
      Real.rpow_pos_of_pos (mul_pos hc (Real.rpow_pos_of_pos (add_pos hU hσ) _)) _
    exact Real.log_le_log hpos (hbound t (U+σ) ht.1 (by linarith [ht.2]))
  · let d := c*(1+σ)^(-r)
    have hd : 0 < d := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨d^q,Real.rpow_pos_of_pos hd _,fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have he := hbound t ((1+σ)*t) ht0 (by nlinarith)
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+σ) ht0.le, ← mul_assoc,
      Real.mul_rpow hd.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le] at he
    simpa only [d,neg_mul,mul_comm r q] using he

end BCCK.SourceHeatProfileLowerArithmetic
