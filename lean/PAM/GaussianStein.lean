module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integration by parts for the standard Gaussian law

The integrability version of integration by parts removes boundary-limit assumptions.
All three integrability hypotheses concern actual functions under the Gaussian law.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.GaussianStein

/-- Integrability under the standard Gaussian law is weighted Lebesgue integrability. -/
theorem integrable_pdf_mul_iff (f : ℝ → ℝ) :
    Integrable (fun x ↦ gaussianPDFReal 0 1 x * f x) volume ↔
      Integrable f (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (μ := volume) (g := f)
      (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall
        (fun _ ↦ gaussianPDF_lt_top))).symm

/-- The standard Gaussian density has derivative minus x times itself. -/
theorem hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  convert h using 1 <;> dsimp
  ring

/-- Gaussian integration by parts with integrability replacing explicit boundary limits. -/
theorem integral_mul_eq_integral_deriv (f f' : ℝ → ℝ)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 1))
    (hf' : Integrable f' (gaussianReal 0 1))
    (hxf : Integrable (fun x ↦ x * f x) (gaussianReal 0 1)) :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hi : Integrable (fun x ↦ f x * (-x * gaussianPDFReal 0 1 x)) volume := by
    convert ((integrable_pdf_mul_iff _).mpr hxf).neg using 1
    ext x
    simp only [Pi.neg_apply]
    ring
  have hj : Integrable (fun x ↦ f' x * gaussianPDFReal 0 1 x) volume := by
    simpa only [mul_comm] using (integrable_pdf_mul_iff _).mpr hf'
  have hk : Integrable (fun x ↦ f x * gaussianPDFReal 0 1 x) volume := by
    simpa only [mul_comm] using (integrable_pdf_mul_iff _).mpr hf
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hderiv x) (fun x _ ↦ hasDerivAt_pdf x) hi hj hk
  have hleft : (∫ x, f x * (-x * gaussianPDFReal 0 1 x)) =
      -(∫ x, x * f x ∂gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x ↦ by simp only [smul_eq_mul]; ring)
  have hright : (∫ x, f' x * gaussianPDFReal 0 1 x) =
      ∫ x, f' x ∂gaussianReal 0 1 := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x ↦ mul_comm _ _)
  rw [hleft, hright] at he
  exact neg_injective he

end PAM.GaussianStein
