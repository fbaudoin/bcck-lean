module

public import BCCK.HeatTailDilation

/-! # Exact sub-Gaussian profile domination by a dilated original heat kernel

A fixed structural time dilation dominates every chosen positive exponential
profile coefficient by the original lower heat bound. The dilation is at least
one and is chosen before all endpoints and positive times.
-/

@[expose] public section
open Set
noncomputable section
namespace BCCK.HeatProfileDilation

/-- The positive structural time dilation, retaining the source exponential coefficients. -/
def scale (q b C : ℝ) : ℝ := HeatTailDilation.dilation q (min b C) C

/-- The corresponding exact original heat-kernel coefficient. -/
def constant (r q b c C : ℝ) : ℝ := scale q b C ^ r / c

/-- The structural dilation is positive. -/
theorem scale_pos (q b C : ℝ) (hb : 0 < b) (hC : 0 < C) : 0 < scale q b C :=
  HeatTailDilation.dilation_pos (lt_min hb hC) hC

/-- Its defining original coefficient ratio guarantees a dilation of at least one. -/
theorem one_le_scale (q b C : ℝ) (hq : 0 < q) (hb : 0 < b) (hC : 0 < C) :
    1 ≤ scale q b C := by
  apply Real.one_le_rpow
  · apply (one_le_div (lt_min hb hC)).mpr
    linarith [min_le_right b C]
  · exact (one_div_pos.mpr hq).le

/-- The structural prefactor is genuinely positive. -/
theorem constant_pos (r q b c C : ℝ) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) :
    0 < constant r q b c C := div_pos (Real.rpow_pos_of_pos (scale_pos q b C hb hC) _) hc

variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)

include hq hc hC hlower in
/-- A chosen positive exponential profile is bounded by one fixed dilated original heat kernel. -/
theorem profile_bound (b : ℝ) (hb : 0 < b) (t : ℝ) (ht : 0 < t) (x z : X) :
    t ^ (-r) * Real.exp (-(b * (dist x z ^ dw / t) ^ q)) ≤
      constant r q b c C * p (scale q b C * t) x z := by
  have hθ := scale_pos q b C hb hC
  have hA := constant_pos r q b c C hb hc hC
  have hpow : constant r q b c C * (c * (scale q b C * t) ^ (-r)) = t ^ (-r) := by
    rw [constant, Real.mul_rpow hθ.le ht.le, Real.rpow_neg hθ.le]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hθ r).ne']
  have he := HeatTailDilation.dilation_exponent dw q (min b C) C (dist x z) t
    hq (lt_min hb hC) hC dist_nonneg ht
  change C * (dist x z ^ dw / (scale q b C * t)) ^ q =
    (min b C / 2) * (dist x z ^ dw / t) ^ q at he
  have hl := mul_le_mul_of_nonneg_left
    (hlower (scale q b C * t) (mul_pos hθ ht) x z) hA.le
  rw [← mul_assoc, hpow, he] at hl
  apply le_trans _ hl
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le (-r))
  apply Real.exp_le_exp.mpr
  have hH : 0 ≤ (dist x z ^ dw / t) ^ q :=
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _
  have hmin : min b C / 2 ≤ b := by linarith [min_le_left b C, lt_min hb hC]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hmin hH)

include hq hc hC hlower in
/-- The exact source quantifier order chooses both constants before every time and spatial pair. -/
theorem exists_comparison (b : ℝ) (hb : 0 < b) :
    ∃ A : ℝ, 0 < A ∧ ∃ d : ℝ, 1 ≤ d ∧ ∀ t > 0, ∀ x z,
      t ^ (-r) * Real.exp (-(b * (dist x z ^ dw / t) ^ q)) ≤ A * p (d * t) x z :=
  ⟨constant r q b c C, constant_pos r q b c C hb hc hC,
    scale q b C, one_le_scale q b C hq hb hC,
    profile_bound p r dw q c C hq hc hC hlower b hb⟩

end BCCK.HeatProfileDilation
