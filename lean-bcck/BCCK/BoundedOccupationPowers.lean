module

public import BCCK.BoundedOccupationLimit

/-! # Convergence of each finite exponential coefficient under heat approximation -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace BCCK.BoundedOccupationPowers

variable {S A I : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (dt : Measure S) [IsFiniteMeasure dt] (Q : Measure A) [IsFiniteMeasure Q]
  (l : Filter I) [l.IsCountablyGenerated] (F : I → S × A → ℝ) (G : S × A → ℝ)
  (hF : ∀ᶠ i in l, Measurable (F i)) (hG : Measurable G)
  (M : ℝ) (hM : 0 ≤ M)
  (hFb : ∀ᶠ i in l, ∀ z, ‖F i z‖ ≤ M) (hGb : ∀ z, ‖G z‖ ≤ M)

local notation "Aver" => fun (f : S × A → ℝ) a ↦ ∫ t, f (t, a) ∂dt

omit [MeasurableSpace A] in
private theorem norm_average (f : S × A → ℝ) (hf : ∀ z, ‖f z‖ ≤ M) (a : A) :
    ‖Aver f a‖ ≤ M * dt.real Set.univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall (fun t ↦ hf (t, a)))

include hF hG hFb hGb hM in
/-- The positive-time marginal approximation controls the expectation of
each actual signed weighted occupation power. -/
theorem tendsto (w : A → ℝ) (hw : MemLp w ∞ Q) (β : ℝ) (n : ℕ)
    (h : ∀ᵐ t ∂dt, Tendsto (fun i ↦ ∫ a, ‖F i (t, a) - G (t, a)‖ ∂Q) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ a, w a * (β * Aver (F i) a) ^ n / n.factorial ∂Q) l
      (𝓝 (∫ a, w a * (β * Aver G a) ^ n / n.factorial ∂Q)) := by
  let U := M * dt.real Set.univ
  let C := ‖β‖ * U
  let K := lpNorm w ∞ Q * ‖β‖ * n * C ^ (n - 1) / (n.factorial : ℝ)
  have hU : 0 ≤ U := mul_nonneg hM measureReal_nonneg
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hU
  have hu := (BoundedOccupationLimit.error dt Q l F G hF hG M hFb hGb h).const_mul K
  simp only [mul_zero] at hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall (fun _ ↦ norm_nonneg _)
  · filter_upwards [hF, hFb] with i hi hbi
    have havg (f : S × A → ℝ) (hf : Measurable f) : Measurable (Aver f) :=
      (show Measurable (Function.uncurry (fun t a ↦ f (t, a))) from hf).stronglyMeasurable.integral_prod_left.measurable
    have hbound (f : S × A → ℝ) (hf : ∀ z, ‖f z‖ ≤ M) (a : A) :
        ‖β * Aver f a‖ ≤ C := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_average dt M f hf a) (norm_nonneg _)
    have hInt (f : S × A → ℝ) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ M) :
        Integrable (fun a ↦ w a * (β * Aver f a) ^ n / n.factorial) Q := by
      have he : AEStronglyMeasurable (fun a ↦ w a * (β * Aver f a) ^ n / n.factorial) Q := by
        simp only [mul_div_assoc]
        exact hw.aestronglyMeasurable.mul
          ((((havg f hf).const_mul β).pow_const n).div_const (n.factorial : ℝ)).aestronglyMeasurable
      apply Integrable.of_bound he (lpNorm w ∞ Q * C ^ n / n.factorial)
      filter_upwards [ae_le_lpNorm_exponent_top hw] with a ha
      rw [norm_div, norm_mul, norm_pow, Real.norm_natCast]
      exact div_le_div_of_nonneg_right
        (mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg _) (hbound f hb a) n)
          (pow_nonneg (norm_nonneg _) _) lpNorm_nonneg) (Nat.cast_nonneg _)
    have hDiff : Integrable (fun a ↦ ‖Aver (F i) a - Aver G a‖) Q := by
      apply Integrable.of_bound (((havg (F i) hi).sub (havg G hG)).norm.aestronglyMeasurable)
        (U + U)
      apply ae_of_all
      intro a
      simp only [norm_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_average dt M (F i) hbi a) (norm_average dt M G hGb a))
    rw [← integral_sub (hInt (F i) hi hbi) (hInt G hG hGb), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ norm_nonneg _)) (hDiff.const_mul K) ?_)
    filter_upwards [ae_le_lpNorm_exponent_top hw] with a ha
    rw [← sub_div, ← mul_sub, norm_div, norm_mul, Real.norm_natCast]
    have hp : ‖(β * Aver (F i) a) ^ n - (β * Aver G a) ^ n‖ ≤
        (‖β‖ * ‖Aver (F i) a - Aver G a‖) * n * C ^ (n - 1) := by
      have hb := abs_pow_sub_pow_le (β * Aver (F i) a) (β * Aver G a) n
      simp only [← Real.norm_eq_abs, ← mul_sub, norm_mul] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)))
      have hx := max_le (hbound (F i) hbi a) (hbound G hGb a)
      simpa only [norm_mul] using
        (pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) hx (n - 1))
    calc
      _ ≤ lpNorm w ∞ Q * ((‖β‖ * ‖Aver (F i) a - Aver G a‖) * n * C ^ (n - 1)) /
          n.factorial :=
        div_le_div_of_nonneg_right
          (mul_le_mul ha hp (norm_nonneg _) lpNorm_nonneg) (Nat.cast_nonneg _)
      _ = _ := by dsimp only [K]; ring

end BCCK.BoundedOccupationPowers
