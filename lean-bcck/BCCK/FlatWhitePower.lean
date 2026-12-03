module

public import BCCK.FlatWhiteEnergy

/-! # Exact flat-data white energy coefficients for a power heat diagonal -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace BCCK.FlatWhitePower

/-- Gamma-normalized scalar coefficient of a positive substitution power. -/
def coefficient (a z : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  z^n * t^((n:ℝ)*a) / Real.Gamma ((n:ℝ)*a+1)

theorem coefficient_nonneg (a z : ℝ) (ha : 0 < a) (hz : 0 ≤ z)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ coefficient a z n t := by
  unfold coefficient
  exact div_nonneg (mul_nonneg (pow_nonneg hz _) (Real.rpow_nonneg ht _))
    (Real.Gamma_pos_of_pos (by positivity)).le

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (initial : ℝ → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hi : Measurable (Function.uncurry initial))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (hOne : ∀ t > 0, ∀ x, initial t x = 1)
  (a A : ℝ) (ha : 0 < a) (hA : 0 ≤ A)
  (hdiag : ∀ t > 0, ∀ x, p (2*t) x x = A*t^(a-1))

local notation "z" => (β^2*A*Real.Gamma a)

include hp hi hsym hCK hOne ha hA hdiag in
/-- The actual flat-data white chaos energies give the exact power coefficients. -/
theorem energy_eq (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    FlatWhiteEnergy.energy μ p initial β n T x =
      ENNReal.ofReal (coefficient a z n T) := by
  induction n generalizing T x with
  | zero =>
    simp [FlatWhiteEnergy.energy, WhiteHeatChainRecursion.chain, coefficient, hOne T hT x,
      Real.Gamma_one]
  | succ n ih =>
    have hz : 0 ≤ z := mul_nonneg (mul_nonneg (sq_nonneg β) hA)
      (Real.Gamma_pos_of_pos ha).le
    let b := (n:ℝ)*a+1
    have hb : 0 < b := by dsimp [b]; positivity
    let L := z^n * A / Real.Gamma b
    have hL : 0 ≤ L := div_nonneg (mul_nonneg (pow_nonneg hz _) hA)
      (Real.Gamma_pos_of_pos hb).le
    rw [FlatWhiteEnergy.succ_eq μ p initial β hp hi hsym hCK n T x
      (fun s ↦ ENNReal.ofReal (coefficient a z n s))
      (fun s hs y ↦ ih s hs.1 y)]
    have hfactor : (∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (coefficient a z n s) *
        ENNReal.ofReal (p (2*(T-s)) x x)) =
        ∫⁻ s in Ioo (0:ℝ) T, ENNReal.ofReal (L*(s^(b-1)*(T-s)^(a-1))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← ENNReal.ofReal_mul (coefficient_nonneg a z ha hz n s hs.1.le),
        hdiag (T-s) (sub_pos.mpr hs.2) x]
      congr 1
      dsimp only [coefficient, L, b]
      rw [add_sub_cancel_right]
      ring
    have hnonneg : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) T),
        0 ≤ L*(s^(b-1)*(T-s)^(a-1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg hL (mul_nonneg (Real.rpow_nonneg hs.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
    rw [hfactor, ← ofReal_integral_eq_lintegral_ofReal
      ((PowerConvolution.integrable b a T hb ha hT).const_mul L) hnonneg]
    rw [integral_const_mul, PowerConvolution.integral b a T hb ha hT,
      ← ENNReal.ofReal_mul (sq_nonneg β)]
    congr 1
    have he : b+a = ((n+1:ℕ):ℝ)*a+1 := by
      push_cast
      dsimp [b]
      ring
    have hep : b+a-1 = ((n+1:ℕ):ℝ)*a := by rw [he, add_sub_cancel_right]
    rw [coefficient, hep, he, pow_succ]
    dsimp only [L]
    field_simp [(Real.Gamma_pos_of_pos hb).ne']
    ring

end BCCK.FlatWhitePower
