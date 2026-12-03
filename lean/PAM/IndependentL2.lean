module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration

/-!
# Products with independent square-integrable increments

These facts permit unbounded L² predictable coefficients in elementary
stochastic integrals. Independence is a hypothesis about actual random
variables, not a consequence of their marginal moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PAM.IndependentL2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H D E : Ω → ℝ}

/-- Independence makes the product of two L² variables L²; no boundedness
hypothesis on either factor is imposed. -/
theorem memLp_mul (hHD : IndepFun H D μ) (hH : MemLp H 2 μ) (hD : MemLp D 2 μ) :
    MemLp (fun ω ↦ H ω * D ω) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (hH.aestronglyMeasurable.mul hD.aestronglyMeasurable)).2
  have hs := (hHD.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
    hH.integrable_sq hD.integrable_sq
  simpa only [Pi.mul_def, mul_pow, Function.comp_apply, id_eq] using hs

/-- The exact second moment factorization for independent L² variables. -/
theorem integral_sq_mul (hHD : IndepFun H D μ) (hH : MemLp H 2 μ)
    (hD : MemLp D 2 μ) :
    (∫ ω, (H ω * D ω)^2 ∂μ) =
      (∫ ω, H ω^2 ∂μ) * ∫ ω, D ω^2 ∂μ := by
  simpa only [Pi.mul_def, mul_pow, Function.comp_apply, id_eq] using
    (hHD.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
      hH.integrable_sq.aestronglyMeasurable hD.integrable_sq.aestronglyMeasurable

/-- Centering of an independent increment implies centering after multiplication
by any integrable coefficient. Both product integrability and centering hold. -/
theorem integrable_mul_and_integral_eq_zero (hHD : IndepFun H D μ)
    (hH : Integrable H μ) (hD : Integrable D μ) (hzero : (∫ ω, D ω ∂μ) = 0) :
    Integrable (fun ω ↦ H ω * D ω) μ ∧ (∫ ω, H ω * D ω ∂μ) = 0 := by
  refine ⟨hHD.integrable_mul hH hD, ?_⟩
  rw [hHD.integral_fun_mul_eq_mul_integral hH.aestronglyMeasurable hD.aestronglyMeasurable,
    hzero, mul_zero]

/-- A predictable coefficient independent of a *joint* increment pair factors
out of its product moment. Pairwise independence is not substituted for joint
independence. Integrability of the triple product is proved as well. -/
theorem integrable_triple_and_integral_eq (hHDE : IndepFun H (fun ω ↦ (D ω, E ω)) μ)
    (hH : Integrable H μ) (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) :
    Integrable (fun ω ↦ H ω * (D ω * E ω)) μ ∧
      (∫ ω, H ω * (D ω * E ω) ∂μ) =
        (∫ ω, H ω ∂μ) * ∫ ω, D ω * E ω ∂μ := by
  have hDE : Integrable (fun ω ↦ D ω * E ω) μ := hD.integrable_mul hE
  have hind : IndepFun H (fun ω ↦ D ω * E ω) μ :=
    hHDE.comp measurable_id (measurable_fst.mul measurable_snd)
  exact ⟨hind.integrable_mul hH hDE,
    hind.integral_fun_mul_eq_mul_integral hH.aestronglyMeasurable hDE.aestronglyMeasurable⟩

end PAM.IndependentL2
