module
public import BCCK.OscillationMinorization
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Explicit geometric oscillation decay gives a power modulus.
This is a downstream scalar lemma, not a supplied caloric regularity assertion. -/
@[expose] public section
noncomputable section
namespace BCCK.OscillationHolder

/-- Iteration of a true nonnegative contraction preserves the initial structural amplitude. -/
theorem iterate (a : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hstep : ∀ n, a (n+1) ≤ θ * a n) : ∀ n, a n ≤ θ^n * a 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a (n+1) ≤ θ * a n := hstep n
      _ ≤ θ * (θ^n * a 0) := mul_le_mul_of_nonneg_left ih hθ
      _ = θ^(n+1) * a 0 := by ring

/-- At every intermediate positive radius the discrete geometric bound yields its exact
power modulus, with one structural multiplicative loss δ^(-κ). -/
theorem modulus (ω : ℝ → ℝ) (hmono : Monotone ω) (δ κ R A : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hκ : 0 < κ) (hR : 0 < R) (hA : 0 ≤ A)
    (hscale : ∀ n : ℕ, ω (δ^n * R) ≤ (δ^κ)^n * A)
    (d : ℝ) (hd : 0 < d) (hdR : d ≤ R) :
    ω d ≤ δ^(-κ) * A * (d/R)^κ := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hd hR)
    ((div_le_one hR).mpr hdR) hδ hδ1
  have hdn : d ≤ δ^n * R := (div_le_iff₀ hR).mp hn'
  have hpn : δ^n ≤ (d/R)/δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa only [pow_succ] using hn.le
  have hp : (δ^κ)^n ≤ ((d/R)/δ)^κ := by
    calc
      _ = (δ^n)^κ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
          mul_comm κ (n : ℝ), Real.rpow_mul hδ.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hδ.le _) hpn hκ.le
  calc
    ω d ≤ ω (δ^n * R) := hmono hdn
    _ ≤ (δ^κ)^n * A := hscale n
    _ ≤ ((d/R)/δ)^κ * A := mul_le_mul_of_nonneg_right hp hA
    _ = δ^(-κ) * A * (d/R)^κ := by
      rw [Real.div_rpow (div_nonneg hd.le hR.le) hδ.le,
        div_eq_mul_inv, ← Real.rpow_neg hδ.le]
      ring

/-- Every geometric contraction has a positive Hölder exponent below one after weakening
the contraction if necessary. Both the exponent and its one-step bound are structural. -/
theorem exists_exponent (δ θ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ θ ≤ δ^κ := by
  let κ := min ((Real.log θ / Real.log δ)/2) (1/2)
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ hθ1
  have hratio : 0 < Real.log θ / Real.log δ := div_pos_of_neg_of_neg hlogθ hlogδ
  have hκ : 0 < κ := lt_min (half_pos hratio) (by norm_num)
  refine ⟨κ, hκ, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  apply (Real.le_rpow_iff_log_le hθ hδ).mpr
  have hk : κ ≤ Real.log θ / Real.log δ :=
    (min_le_left _ _).trans (half_le_self hratio.le)
  have hh := (le_div_iff_of_neg hlogδ).mp hk
  exact hh

/-- The exponent and multiplicative constant are chosen before every radius, initial
amplitude and oscillation function. The only functional input is actual scale contraction. -/
theorem exists_modulus (δ θ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < C ∧
      ∀ (ω : ℝ → ℝ), Monotone ω → ∀ R > 0, ∀ A ≥ 0, ω R ≤ A →
        (∀ n : ℕ, ω (δ^(n+1)*R) ≤ θ * ω (δ^n*R)) →
        ∀ d > 0, d ≤ R → ω d ≤ C * A * (d/R)^κ := by
  obtain ⟨κ, hκ, hκ1, hθκ⟩ := exists_exponent δ θ hδ hδ1 hθ hθ1
  refine ⟨κ, δ^(-κ), hκ, hκ1, Real.rpow_pos_of_pos hδ _, ?_⟩
  intro ω hmono R hR A hA hinit hstep d hd hdR
  apply modulus ω hmono δ κ R A hδ hδ1 hκ hR hA _ d hd hdR
  intro n
  have hi := iterate (fun n : ℕ ↦ ω (δ^n*R)) θ hθ.le hstep n
  simp only [pow_zero, one_mul] at hi
  calc
    ω (δ^n*R) ≤ θ^n * ω R := hi
    _ ≤ θ^n * A := mul_le_mul_of_nonneg_left hinit (pow_nonneg hθ.le _)
    _ ≤ (δ^κ)^n * A := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hθ.le hθκ n) hA

end BCCK.OscillationHolder
