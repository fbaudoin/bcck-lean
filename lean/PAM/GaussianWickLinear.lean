module

public import PAM.GaussianWickSeries
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# A linear test against an actual compensated Gaussian exponential

The moment-generating derivative gives the exact tilted mean, including
zero variance. L2 membership separately supplies genuine product integrability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace PAM.GaussianWickLinear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Ω → ℝ} {v : ℝ≥0}

/-- A Gaussian variable times its compensated exponential is genuinely integrable. -/
theorem integrable_mul_scalar (hX : HasLaw X (gaussianReal 0 v) μ) (c : ℝ) :
    Integrable (fun ω ↦ X ω * GaussianWickExponential.scalar X v c ω) μ := by
  have := hX.isProbabilityMeasure
  exact ((hX.memLp (memLp_id_gaussianReal' 2 (by norm_num))).mul
    (GaussianWickSeries.memLp_scalar hX c)).integrable le_rfl

/-- The exact tilted first moment of the scalar Gaussian, without dividing by variance. -/
theorem integral_id_mul_exp (v : ℝ≥0) (c : ℝ) :
    (∫ x : ℝ, x * Real.exp (c * x) ∂gaussianReal 0 v) =
      (v : ℝ) * c * Real.exp (v * c ^ 2 / 2) := by
  have hd := deriv_mgf (X := id) (μ := gaussianReal 0 v) (t := c) (by simp)
  simp only [id_eq] at hd
  rw [← hd, mgf_id_gaussianReal]
  convert ((((hasDerivAt_id c).pow 2).const_mul (v : ℝ)).div_const 2).exp.deriv using 1 <;> simp
  ring

/-- Compensation cancels the Gaussian moment factor and leaves exactly c times variance. -/
theorem integral_mul_scalar (hX : HasLaw X (gaussianReal 0 v) μ) (c : ℝ) :
    (∫ ω, X ω * GaussianWickExponential.scalar X v c ω ∂μ) = c * v := by
  have he : (fun ω ↦ X ω * GaussianWickExponential.scalar X v c ω) =
      (fun ω ↦ (X ω * Real.exp (c * X ω)) * Real.exp (-(c ^ 2 * v / 2))) := by
    funext ω
    rw [GaussianWickExponential.scalar, Real.exp_sub, Real.exp_neg]
    ring
  have ht := hX.integral_comp (f := fun x : ℝ ↦ x * Real.exp (c * x)) (by fun_prop)
  simp only [Function.comp_apply] at ht
  rw [he, integral_mul_const, ht, integral_id_mul_exp]
  rw [mul_assoc, ← Real.exp_add]
  have hz : (v : ℝ) * c ^ 2 / 2 + -(c ^ 2 * v / 2) = 0 := by ring
  rw [hz, Real.exp_zero, mul_one, mul_comm]

end PAM.GaussianWickLinear
