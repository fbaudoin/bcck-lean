module
public import BCCK.GaussianLinearStein
public import Mathlib.Algebra.BigOperators.Pi

/-! # Genuine directional finite Gaussian integration by parts

Literal Gaussian coordinate identities are summed with actual integrability.
Polynomial growth supplies each summand integrability; no directional Stein
identity is assumed.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianDirectionalStein

/-- The literal selected-coordinate derivative vector is the standard basis vector. -/
theorem insert_one_zero (n : ℕ) (i : Fin (n + 1)) :
    (i.insertNth 1 (0 : Fin n → ℝ) : Fin (n + 1) → ℝ) = Pi.single i 1 := by
  ext j
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
  · simp
  · simp

/-- Polynomial growth derives actual integrability of each fixed derivative direction. -/
theorem integrable_derivative_vector {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (A : (Fin n → ℝ) →L[ℝ] E)
    (L : E → E →L[ℝ] ℝ) (hL : Continuous L) (v : E) (C : ℝ) (k : ℕ)
    (hb : ∀ y, ‖L y‖ ≤ C * (1 + ‖y‖) ^ k) :
    Integrable (fun z ↦ L (A z) v) (FiniteGaussianStein.law n) := by
  apply FiniteGaussianStein.integrable_of_polynomial_growth n _
    ((hL.comp A.continuous).clm_apply continuous_const).measurable.aestronglyMeasurable
    (C * (1 + ‖A‖) ^ k * ‖v‖) k
  intro z
  calc
    ‖L (A z) v‖ ≤ ‖L (A z)‖ * ‖v‖ := (L (A z)).le_opNorm v
    _ ≤ ((C * (1 + ‖A‖) ^ k) * (1 + ‖z‖) ^ k) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (GaussianLinearStein.growth_comp_linear A L C k hb z) (norm_nonneg v)
    _ = _ := by ring

/-- Polynomial growth derives actual integrability of every coordinate-weighted pullback. -/
theorem integrable_coordinate_product {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (i : Fin n) (A : (Fin n → ℝ) →L[ℝ] E)
    (f : E → ℝ) (hf : Continuous f) (C : ℝ) (k : ℕ)
    (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) :
    Integrable (fun z ↦ z i * f (A z)) (FiniteGaussianStein.law n) := by
  let B := C * (1 + ‖A‖) ^ k
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hb 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply FiniteGaussianStein.integrable_of_polynomial_growth n _
    ((continuous_apply i).mul (hf.comp A.continuous)).measurable.aestronglyMeasurable B (k + 1)
  intro z
  calc
    ‖z i * f (A z)‖ = ‖z i‖ * ‖f (A z)‖ := norm_mul _ _
    _ ≤ ‖z‖ * (B * (1 + ‖z‖) ^ k) :=
      mul_le_mul (norm_le_pi_norm z i)
        (GaussianLinearStein.growth_comp_linear A f C k hb z) (norm_nonneg _) (norm_nonneg _)
    _ ≤ (1 + ‖z‖) * (B * (1 + ‖z‖) ^ k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = B * (1 + ‖z‖) ^ (k + 1) := by rw [pow_succ]; ring

/-- Genuine directional finite Gaussian integration by parts with all integrabilities derived. -/
theorem integral_form_mul_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (a : Fin (n + 1) → ℝ) (A : (Fin (n + 1) → ℝ) →L[ℝ] E)
    (f : E → ℝ) (L : E → E →L[ℝ] ℝ)
    (hf : ∀ y, HasFDerivAt f (L y) y) (hL : Continuous L)
    (C C' : ℝ) (k k' : ℕ)
    (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    (hdb : ∀ y, ‖L y‖ ≤ C' * (1 + ‖y‖) ^ k') :
    (∫ z, (∑ i, a i * z i) * f (A z) ∂FiniteGaussianStein.law (n + 1)) =
      ∫ z, L (A z) (A a) ∂FiniteGaussianStein.law (n + 1) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun y ↦ (hf y).continuousAt)
  have hi (i : Fin (n + 1)) := integrable_coordinate_product (n + 1) i A f hfc C k hb
  have hd (i : Fin (n + 1)) := integrable_derivative_vector (n + 1) A L hL
    (A (Pi.single i 1)) C' k' hdb
  have he (i : Fin (n + 1)) :=
    GaussianLinearStein.integral_coordinate_mul_linear n i A f L hf hL C C' k k' hb hdb
  simp only [insert_one_zero] at he
  have ha : (∑ i : Fin (n + 1), a i • Pi.single i (1 : ℝ)) = a :=
    (pi_eq_sum_univ' a).symm
  calc
    _ = ∫ z, ∑ i, a i * (z i * f (A z)) ∂FiniteGaussianStein.law (n + 1) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, a i * ∫ z, z i * f (A z) ∂FiniteGaussianStein.law (n + 1) := by
      rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul (a i))]
      simp only [integral_const_mul]
    _ = ∑ i, a i * ∫ z, L (A z) (A (Pi.single i 1))
        ∂FiniteGaussianStein.law (n + 1) := by simp only [he]
    _ = ∫ z, ∑ i, a i * L (A z) (A (Pi.single i 1))
        ∂FiniteGaussianStein.law (n + 1) := by
      rw [integral_finsetSum _ (fun i _ ↦ (hd i).const_mul (a i))]
      simp only [integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      conv_rhs => rw [← ha, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]

end BCCK.GaussianDirectionalStein
