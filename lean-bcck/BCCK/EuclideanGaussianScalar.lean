module
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Scalar heat densities with exact variance addition -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace BCCK.EuclideanGaussianScalar

/-- The genuine scalar normal density with mean x and real variance v. -/
def pdf (v x y : ℝ) : ℝ := gaussianPDFReal x v.toNNReal y

/-- Positive variances recover the exact ordinary real Gaussian formula. -/
theorem pdf_formula (v x y : ℝ) (hv : 0 < v) :
    pdf v x y = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y-x)^2/(2*v)) := by
  rw [pdf, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le]

theorem pdf_pos (v x y : ℝ) (hv : 0 < v) : 0 < pdf v x y :=
  gaussianPDFReal_pos x v.toNNReal y (Real.toNNReal_pos.mpr hv).ne'

theorem pdf_integrable (v x : ℝ) : Integrable (pdf v x) :=
  integrable_gaussianPDFReal x v.toNNReal

theorem pdf_mass (v x : ℝ) (hv : 0 < v) : (∫ y, pdf v x y) = 1 :=
  integral_gaussianPDFReal_eq_one x (Real.toNNReal_pos.mpr hv).ne'

theorem pdf_symmetric (v x y : ℝ) (hv : 0 < v) : pdf v x y = pdf v y x := by
  rw [pdf_formula v x y hv, pdf_formula v y x hv, show (y-x)^2 = (x-y)^2 by ring]

/-- Completing the square gives an exact pointwise factorization. -/
theorem pdf_mul (s t x y z : ℝ) (hs : 0 < s) (ht : 0 < t) :
    pdf s x z * pdf t z y =
      pdf (s+t) x y * pdf (s*t/(s+t)) ((t*x+s*y)/(s+t)) z := by
  have hst : 0 < s+t := add_pos hs ht
  have hv : 0 < s*t/(s+t) := div_pos (mul_pos hs ht) hst
  have hsc : 0 ≤ 2 * Real.pi * s := by positivity
  have htc : 0 ≤ 2 * Real.pi * (s+t) := by positivity
  have hcoeff : Real.sqrt (2 * Real.pi * s) * Real.sqrt (2 * Real.pi * t) =
      Real.sqrt (2 * Real.pi * (s+t)) * Real.sqrt (2 * Real.pi * (s*t/(s+t))) := by
    rw [← Real.sqrt_mul hsc, ← Real.sqrt_mul htc]
    congr 1
    field_simp
  have hexp : -(z-x)^2/(2*s) + -(y-z)^2/(2*t) =
      -(y-x)^2/(2*(s+t)) + -(z-(t*x+s*y)/(s+t))^2/(2*(s*t/(s+t))) := by
    field_simp
    ring
  rw [pdf_formula s x z hs, pdf_formula t z y ht, pdf_formula (s+t) x y hst,
    pdf_formula (s*t/(s+t)) ((t*x+s*y)/(s+t)) z hv]
  calc
    _ = (Real.sqrt (2*Real.pi*s) * Real.sqrt (2*Real.pi*t))⁻¹ *
          Real.exp (-(z-x)^2/(2*s) + -(y-z)^2/(2*t)) := by
      rw [mul_inv, Real.exp_add]
      ring
    _ = _ := by
      rw [hcoeff, hexp, mul_inv, Real.exp_add]
      ring

/-- Every row-product integral exists and gives the exact scalar transition density. -/
theorem chapman (s t x y : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun z ↦ pdf s x z * pdf t z y) ∧
      (∫ z, pdf s x z * pdf t z y) = pdf (s+t) x y := by
  simp_rw [pdf_mul s t x y _ hs ht]
  exact ⟨(pdf_integrable _ _).const_mul _, by
    rw [integral_const_mul, pdf_mass _ _ (by positivity), mul_one]⟩

end BCCK.EuclideanGaussianScalar
