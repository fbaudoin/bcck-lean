module

public import BCCK.SubGaussianOffDiagonalProfile

/-! # Actual structural offdiagonal heat bounds

The source upper profile itself gives a constant uniform over every positive
time and pair at a prescribed positive separation. Small-time estimates retain
the full exponential separation factor. No exit or killed bound is assumed.
-/

@[expose] public section
noncomputable section
namespace BCCK.SubGaussianOffDiagonalHeat

/-- The original geometric power is kept exactly when normalizing the time scale. -/
theorem scale_power (δ dw r : ℝ) (hδ : 0 ≤ δ) :
    (δ ^ dw) ^ (-r) = δ ^ (-(dw * r)) := by
  rw [← Real.rpow_mul hδ]
  congr 1
  ring

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hdw : 0 < dw) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hupper : ∀ t > 0, ∀ x y,
    p t x y ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ q)))

include hdw hq hc hC hupper in
/-- Geometric separation reduces the source heat upper bound to the actual scalar profile. -/
theorem profile_upper (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : 0 < t) (x y : X)
    (hsep : δ ≤ dist x y) :
    p t x y ≤ C * SubGaussianOffDiagonalProfile.profile r q c (δ ^ dw) t := by
  have hpow : (δ ^ dw / t) ^ q ≤ (dist x y ^ dw / t) ^ q :=
    Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hδ.le _) ht.le)
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hδ.le hsep hdw.le) ht.le) hq.le
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hpow hc.le))
  calc
    _ ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ q)) := hupper t ht x y
    _ ≤ C * t ^ (-r) * Real.exp (-(c * (δ ^ dw / t) ^ q)) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
    _ = _ := by rw [SubGaussianOffDiagonalProfile.profile, mul_assoc]

include hdw hq hc hC hupper in
/-- One structural constant bounds the original heat kernel at every separated pair/time. -/
theorem uniform_bound (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ > 0, ∀ t > 0, ∀ x y,
      δ ≤ dist x y → p t x y ≤ K * δ ^ (-(dw * r)) := by
  obtain ⟨K, hK, hbound⟩ := SubGaussianOffDiagonalProfile.uniform_bound r q c hr hq hc
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro δ hδ t ht x y hsep
  calc
    _ ≤ C * SubGaussianOffDiagonalProfile.profile r q c (δ ^ dw) t :=
      profile_upper p r dw q c C hdw hq hc hC hupper δ hδ t ht x y hsep
    _ ≤ C * (K * (δ ^ dw) ^ (-r)) :=
      mul_le_mul_of_nonneg_left (hbound _ (Real.rpow_pos_of_pos hδ dw) t ht) hC.le
    _ = _ := by rw [scale_power δ dw r hδ.le, mul_assoc]

include hdw hq hc hC hupper in
/-- The original small-time bound retains exponential decay and structural quantifier order. -/
theorem small_time_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ δ > 0, ∀ t > 0, ∀ x y,
      t ≤ δ ^ dw → δ ≤ dist x y →
        p t x y ≤ K * δ ^ (-(dw * r)) * Real.exp (-(c / 2) * (δ ^ dw / t) ^ q) := by
  obtain ⟨K, hK, hbound⟩ := SubGaussianOffDiagonalProfile.small_time_bound r q c hq hc
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro δ hδ t ht x y htime hsep
  calc
    _ ≤ C * SubGaussianOffDiagonalProfile.profile r q c (δ ^ dw) t :=
      profile_upper p r dw q c C hdw hq hc hC hupper δ hδ t ht x y hsep
    _ ≤ C * (K * (δ ^ dw) ^ (-r) * Real.exp (-(c / 2) * (δ ^ dw / t) ^ q)) :=
      mul_le_mul_of_nonneg_left
        (hbound _ (Real.rpow_pos_of_pos hδ dw) t ht htime) hC.le
    _ = _ := by rw [scale_power δ dw r hδ.le]; ring

end BCCK.SubGaussianOffDiagonalHeat
