module

public import PAM.NNRealTimeIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Factorial majorants for locally bounded Volterra inequalities

The argument tests an inequality against continuous deterministic majorants.
It does not require measurability of a supremum over spatial indices.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace PAM.VolterraMajorant

/-- The polynomial remainder in successive Volterra estimates. -/
def remainder (M c : ℝ) (n : ℕ) (t : ℝ) : ℝ := M * (c * t) ^ n / n.factorial

/-- Polynomial majorants are continuous. -/
theorem continuous_remainder (M c : ℝ) (n : ℕ) : Continuous (remainder M c n) := by
  unfold remainder
  fun_prop

/-- A nonnegative coefficient gives a nonnegative remainder on positive time. -/
theorem remainder_nonneg {M c t : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (n : ℕ) : 0 ≤ remainder M c n t := by
  unfold remainder
  positivity

/-- Integrating one factorial majorant produces the next one with its exact constant. -/
theorem integral_remainder (M c : ℝ) (n : ℕ) (t : ℝ≥0) :
    c * (∫ s in Ioc 0 t, remainder M c n s ∂HilbertStepEnergy.timeMeasure) =
      remainder M c (n + 1) t := by
  rw [NNRealTimeIntegral.integral_eq_intervalIntegral]
  simp only [remainder, mul_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Factorial remainders tend to zero at every fixed time. -/
theorem tendsto_remainder (M c t : ℝ) :
    Tendsto (fun n ↦ remainder M c n t) atTop (𝓝 0) := by
  have h := (Real.summable_pow_div_factorial (c * t)).tendsto_atTop_zero.const_mul M
  simpa only [remainder, mul_zero, mul_div_assoc] using h

/-- A locally bounded nonnegative field satisfying the homogeneous Volterra
majorant inequality vanishes. The conclusion is pointwise in time and space. -/
theorem eq_zero_of_majorants {V : Type*} (D : ℝ≥0 → V → ℝ) (T : ℝ≥0)
    (M c : ℝ) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hD : ∀ t ≤ T, ∀ x, 0 ≤ D t x)
    (hbound : ∀ t ≤ T, ∀ x, D t x ≤ M)
    (hstep : ∀ B : ℝ → ℝ, Continuous B →
      (∀ s ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ B s) →
      (∀ s ≤ T, ∀ x, D s x ≤ B s) →
      ∀ t ≤ T, ∀ x, D t x ≤
        c * ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure) :
    ∀ t ≤ T, ∀ x, D t x = 0 := by
  have hiter (n : ℕ) : ∀ t ≤ T, ∀ x, D t x ≤ remainder M c n t := by
    induction n with
    | zero => simpa [remainder] using hbound
    | succ n ih =>
      intro t ht x
      have h := hstep (remainder M c n) (continuous_remainder M c n)
        (fun s hs ↦ remainder_nonneg hM hc hs.1 n) ih t ht x
      rwa [integral_remainder] at h
  intro t ht x
  apply le_antisymm _ (hD t ht x)
  exact ge_of_tendsto (tendsto_remainder M c t)
    (Filter.Eventually.of_forall (fun n ↦ hiter n t ht x))

/-- The exponential solves the inhomogeneous scalar Volterra equation exactly,
including the zero-coefficient case. -/
theorem integral_exp_majorant (A c : ℝ) (t : ℝ≥0) :
    A + c * (∫ s in Ioc 0 t, A * Real.exp (c * s)
      ∂HilbertStepEnergy.timeMeasure) = A * Real.exp (c * t) := by
  rw [NNRealTimeIntegral.integral_eq_intervalIntegral (fun s : ℝ ↦ A * Real.exp (c * s)) t,
    intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm c A, mul_assoc,
    intervalIntegral.mul_integral_comp_mul_left, integral_exp]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- The exact exponential bound follows from continuous-majorant inequalities
and a proved finite-horizon bound; no spatial supremum measurability is assumed. -/
theorem le_exp_of_majorants {V : Type*} (D : ℝ≥0 → V → ℝ) (T : ℝ≥0)
    (M A c : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hbound : ∀ t ≤ T, ∀ x, D t x ≤ M)
    (hstep : ∀ B : ℝ → ℝ, Continuous B →
      (∀ s ∈ Icc (0 : ℝ) (T : ℝ), 0 ≤ B s) →
      (∀ s ≤ T, ∀ x, D s x ≤ B s) →
      ∀ t ≤ T, ∀ x, D t x ≤ A +
        c * ∫ s in Ioc 0 t, B s ∂HilbertStepEnergy.timeMeasure) :
    ∀ t ≤ T, ∀ x, D t x ≤ A * Real.exp (c * t) := by
  let B : ℕ → ℝ → ℝ := fun n s ↦ A * Real.exp (c * s) + remainder M c n s
  have hi (n : ℕ) : ∀ t ≤ T, ∀ x, D t x ≤ B n t := by
    induction n with
    | zero =>
      intro t ht x
      apply (hbound t ht x).trans
      simpa only [B, remainder, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        div_one] using (le_add_of_nonneg_left (mul_nonneg hA (Real.exp_pos (c * t)).le))
    | succ n ih =>
      intro t ht x
      have hcont : Continuous (B n) :=
        (show Continuous (fun s : ℝ ↦ A * Real.exp (c * s)) by fun_prop).add
          (continuous_remainder M c n)
      have h := hstep (B n) hcont (fun s hs ↦ add_nonneg
        (mul_nonneg hA (Real.exp_pos _).le) (remainder_nonneg hM hc hs.1 n)) ih t ht x
      have hb1 : IntegrableOn (fun s : ℝ≥0 ↦ A * Real.exp (c * s)) (Ioc 0 t)
          HilbertStepEnergy.timeMeasure := by
        apply (NNRealTimeIntegral.integrableOn_iff_intervalIntegrable
          (fun s : ℝ ↦ A * Real.exp (c * s)) t).mpr
        exact (show Continuous (fun s : ℝ ↦ A * Real.exp (c * s)) by fun_prop)
          |>.intervalIntegrable _ _
      have hb2 : IntegrableOn (fun s : ℝ≥0 ↦ remainder M c n s) (Ioc 0 t)
          HilbertStepEnergy.timeMeasure := by
        apply (NNRealTimeIntegral.integrableOn_iff_intervalIntegrable _ t).mpr
        exact (continuous_remainder M c n).intervalIntegrable _ _
      dsimp only [B] at h ⊢
      rw [integral_add hb1 hb2, mul_add, ← add_assoc, integral_exp_majorant,
        integral_remainder] at h
      exact h
  intro t ht x
  have hl := (tendsto_remainder M c t).const_add (A * Real.exp (c * t))
  simp only [add_zero] at hl
  exact ge_of_tendsto hl (Filter.Eventually.of_forall (fun n ↦ hi n t ht x))

/-- Square roots of factorial majorants are summable. This is the deterministic
L² estimate needed for summing successive Picard differences. -/
theorem summable_sqrt_pow_div_factorial (a : ℝ) (ha : 0 ≤ a) :
    Summable (fun n : ℕ ↦ Real.sqrt (a ^ n / n.factorial)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * a)
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha4 : a / ((n : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [div_le_iff₀ hn0]
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have heq : a ^ (n + 1) / ((n + 1).factorial : ℝ) =
      (a / ((n : ℝ) + 1)) * (a ^ n / (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), heq,
    Real.sqrt_mul (div_nonneg ha hn0.le)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, ha4⟩

end PAM.VolterraMajorant
