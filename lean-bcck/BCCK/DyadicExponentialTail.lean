module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Uniform dyadic exponential sums for continuum annular tails -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace BCCK.DyadicExponentialTail

/-- The literal dyadic polynomial factor times the exponential profile. -/
def term (d c ℓ : ℝ) (n : ℕ) : ℝ := ((2 : ℝ) ^ n) ^ d * Real.exp (-c * 2 ^ n * ℓ)

/-- The polynomial weight is exactly the real-power notation used in the source series. -/
theorem term_eq_source (d c ℓ : ℝ) (n : ℕ) :
    term d c ℓ n = (2 : ℝ) ^ ((n : ℝ) * d) * Real.exp (-c * 2 ^ n * ℓ) := by
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rfl

/-- Every scalar annular summand is strictly positive. -/
theorem term_pos (d c ℓ : ℝ) (n : ℕ) : 0 < term d c ℓ n := by
  dsimp [term]
  positivity

/-- The exact ratio recurrence makes the super-geometric damping explicit. -/
theorem term_succ (d c ℓ : ℝ) (n : ℕ) :
    term d c ℓ (n + 1) = (2 ^ d * Real.exp (-c * 2 ^ n * ℓ)) * term d c ℓ n := by
  have he : Real.exp (-c * 2 ^ n * ℓ) * Real.exp (-c * 2 ^ n * ℓ) =
      Real.exp (-c * 2 ^ (n + 1) * ℓ) := by
    rw [← Real.exp_add, pow_succ]
    congr 1
    ring
  dsimp [term]
  rw [pow_succ, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 ^ n) (by norm_num)]
  rw [show -c * (2 ^ n * 2) * ℓ = -c * 2 ^ (n + 1) * ℓ by rw [pow_succ]]
  rw [← he]
  ring

/-- Actual summability holds for every real polynomial exponent and positive damping and ℓ. -/
theorem summable (d c ℓ : ℝ) (hc : 0 < c) (hℓ : 0 < ℓ) : Summable (term d c ℓ) := by
  have hp : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have he : Tendsto (fun n : ℕ ↦ Real.exp ((-c * ℓ) * 2 ^ n)) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (by nlinarith))
  have hfac : Tendsto (fun n : ℕ ↦ 2 ^ d * Real.exp (-c * 2 ^ n * ℓ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero, mul_assoc, mul_comm ℓ] using he.const_mul (2 ^ d)
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [hfac.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (term_pos d c ℓ (n + 1)),
    abs_of_pos (term_pos d c ℓ n), term_succ]
  exact mul_le_mul_of_nonneg_right hn (term_pos d c ℓ n).le

/-- Splitting the exponential keeps a uniform fixed-ℓ summable profile. -/
theorem term_bound (d c ℓ : ℝ) (hc : 0 < c) (hℓ : 1 ≤ ℓ) (n : ℕ) :
    term d c ℓ n ≤ Real.exp (-(c / 2) * ℓ) * term d (c / 2) 1 n := by
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hmul : 0 ≤ ((2 : ℝ) ^ n - 1) * (ℓ - 1) := mul_nonneg (by linarith) (by linarith)
  have hexp : -c * 2 ^ n * ℓ ≤ -(c / 2) * ℓ + -(c / 2) * 2 ^ n := by
    nlinarith
  calc
    _ ≤ ((2 : ℝ) ^ n) ^ d * Real.exp (-(c / 2) * ℓ + -(c / 2) * 2 ^ n) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.exp_add]
      dsimp [term]
      simp only [mul_one]
      ring

/-- Uniform structural constants precede every ℓ≥1 in the literal scalar source series. -/
theorem uniform_bound (d c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, 1 ≤ ℓ →
      (∑' n : ℕ, term d c ℓ n) ≤ K * Real.exp (-(c / 2) * ℓ) := by
  have hs := summable d (c / 2) 1 (half_pos hc) zero_lt_one
  let K := (∑' n : ℕ, term d (c / 2) 1 n) + 1
  have hK : 0 < K := by
    have hsum0 : 0 ≤ ∑' n : ℕ, term d (c / 2) 1 n :=
      tsum_nonneg (fun n ↦ (term_pos d (c / 2) 1 n).le)
    dsimp [K]
    linarith
  refine ⟨K, hK, ?_⟩
  intro ℓ hℓ
  calc
    _ ≤ ∑' n : ℕ, Real.exp (-(c / 2) * ℓ) * term d (c / 2) 1 n :=
      (summable d c ℓ hc (zero_lt_one.trans_le hℓ)).tsum_le_tsum
        (term_bound d c ℓ hc hℓ) (hs.mul_left _)
    _ = Real.exp (-(c / 2) * ℓ) * ∑' n : ℕ, term d (c / 2) 1 n := hs.tsum_mul_left _
    _ ≤ K * Real.exp (-(c / 2) * ℓ) := by
      dsimp [K]
      nlinarith [Real.exp_pos (-(c / 2) * ℓ)]


/-- Every real polynomial factor is absorbed uniformly by half of a positive exponential rate. -/
theorem polynomial_absorption (a b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, 1 ≤ ℓ →
      ℓ ^ a * Real.exp (-b * ℓ) ≤ K * Real.exp (-(b / 2) * ℓ) := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hbN : 0 < (b / 2) ^ N := pow_pos (half_pos hb) N
  refine ⟨(N.factorial : ℝ) / (b / 2) ^ N, div_pos hfac hbN, ?_⟩
  intro ℓ hℓ
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have htaylor := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (b / 2 * ℓ) (mul_nonneg (half_pos hb).le hℓ0.le) N)
  rw [mul_pow] at htaylor
  have hp : ℓ ^ (N : ℝ) ≤ (N.factorial : ℝ) / (b / 2) ^ N * Real.exp (b / 2 * ℓ) := by
    rw [Real.rpow_natCast, div_mul_eq_mul_div]
    apply (le_div_iff₀ hbN).mpr
    nlinarith
  calc
    _ ≤ ℓ ^ (N : ℝ) * Real.exp (-b * ℓ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hℓ hN) (Real.exp_pos _).le
    _ ≤ ((N.factorial : ℝ) / (b / 2) ^ N * Real.exp (b / 2 * ℓ)) * Real.exp (-b * ℓ) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The polynomial prefactor in the original annular proof is absorbed with uniform constants. -/
theorem uniform_polynomial_bound (d a c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ ℓ : ℝ, 1 ≤ ℓ →
      ℓ ^ a * (∑' n : ℕ, term d c ℓ n) ≤ K * Real.exp (-(c / 4) * ℓ) := by
  obtain ⟨K₁, hK₁, hs⟩ := uniform_bound d c hc
  obtain ⟨K₂, hK₂, hp⟩ := polynomial_absorption a (c / 2) (half_pos hc)
  refine ⟨K₁ * K₂, mul_pos hK₁ hK₂, ?_⟩
  intro ℓ hℓ
  calc
    _ ≤ ℓ ^ a * (K₁ * Real.exp (-(c / 2) * ℓ)) :=
      mul_le_mul_of_nonneg_left (hs ℓ hℓ) (Real.rpow_nonneg (zero_lt_one.trans_le hℓ).le _)
    _ = K₁ * (ℓ ^ a * Real.exp (-(c / 2) * ℓ)) := by ring
    _ ≤ K₁ * (K₂ * Real.exp (-((c / 2) / 2) * ℓ)) :=
      mul_le_mul_of_nonneg_left (hp ℓ hℓ) hK₁.le
    _ = _ := by rw [show c / 2 / 2 = c / 4 by ring]; ring

end BCCK.DyadicExponentialTail
