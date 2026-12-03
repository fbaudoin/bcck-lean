module
public import BCCK.GaussianSliceDerivative

/-! # Genuine Gaussian integration by parts for arbitrary linear pullbacks

Ordinary Frechet differentiation and polynomial growth give the actual
finite Gaussian identity, including singular linear maps. No covariance
identity or original smooth-cylinder conclusion is assumed.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.GaussianLinearStein

/-- Literal polynomial growth survives every bounded linear pullback with an
explicit finite constant, without any injectivity or rank hypothesis. -/
theorem growth_comp_linear {E F V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] E) (f : E → F) (C : ℝ) (k : ℕ)
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) (z : V) :
    ‖f (A z)‖ ≤ (C * (1 + ‖A‖) ^ k) * (1 + ‖z‖) ^ k := by
  have hC : 0 ≤ C := (norm_nonneg (f 0)).trans (by simpa using hb 0)
  have ha : 1 + ‖A z‖ ≤ (1 + ‖A‖) * (1 + ‖z‖) := by
    nlinarith [A.le_opNorm z, norm_nonneg A, norm_nonneg z]
  calc
    _ ≤ C * (1 + ‖A z‖) ^ k := hb _
    _ ≤ C * ((1 + ‖A‖) * (1 + ‖z‖)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha k) hC
    _ = _ := by rw [mul_pow]; ring

/-- Actual finite Gaussian integration by parts of a Frechet-smooth polynomial-growth
function composed with ANY original linear map. Every integrability is derived. -/
theorem integral_coordinate_mul_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (i : Fin (n + 1)) (A : (Fin (n + 1) → ℝ) →L[ℝ] E)
    (f : E → ℝ) (L : E → E →L[ℝ] ℝ)
    (hf : ∀ y, HasFDerivAt f (L y) y) (hL : Continuous L)
    (C C' : ℝ) (k k' : ℕ)
    (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    (hdb : ∀ y, ‖L y‖ ≤ C' * (1 + ‖y‖) ^ k') :
    (∫ z, z i * f (A z) ∂FiniteGaussianStein.law (n + 1)) =
      ∫ z, L (A z) (A (i.insertNth 1 (0 : Fin n → ℝ)))
        ∂FiniteGaussianStein.law (n + 1) := by
  let v := A (i.insertNth 1 (0 : Fin n → ℝ))
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun y ↦ (hf y).continuousAt)
  have hd : ∀ (z : Fin n → ℝ) (x : ℝ),
      HasDerivAt (fun t ↦ f (A (i.insertNth t z))) (L (A (i.insertNth x z)) v) x :=
    GaussianSliceDerivative.hasDerivAt_linear_slice n i A f L hf
  apply FiniteGaussianStein.integral_coordinate_mul_of_growth n i
    (fun z ↦ f (A z)) (fun z ↦ L (A z) v) hd
    (hfc.comp A.continuous).measurable.aestronglyMeasurable
    ((hL.comp A.continuous).clm_apply continuous_const).measurable.aestronglyMeasurable
    (C * (1 + ‖A‖) ^ k) (C' * (1 + ‖A‖) ^ k' * ‖v‖) k k'
    (growth_comp_linear A f C k hb)
  intro z
  calc
    ‖L (A z) v‖ ≤ ‖L (A z)‖ * ‖v‖ := (L (A z)).le_opNorm v
    _ ≤ ((C' * (1 + ‖A‖) ^ k') * (1 + ‖z‖) ^ k') * ‖v‖ :=
      mul_le_mul_of_nonneg_right (growth_comp_linear A L C' k' hdb z) (norm_nonneg v)
    _ = _ := by ring

end BCCK.GaussianLinearStein
