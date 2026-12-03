module

public import Mathlib.Probability.Moments.ComplexMGF

/-! # Laplace uniqueness for finite positive measures

Equality of all real exponential integrals determines a finite pushed law.
Zero measures are included: the value at zero identifies their total mass.
Only one of the equal transforms needs an explicit all-real integrability
hypothesis, because equality propagates the exponential-integrability domain.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace PAM.FiniteLaplaceUniqueness

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {X : A → ℝ} {Y : B → ℝ}

/-- Equality of moment-generating functions includes the zero-measure boundary. -/
theorem measure_zero_iff_of_mgf_eq (h : mgf X μ = mgf Y ν) : μ = 0 ↔ ν = 0 := by
  have hm : μ.real univ = ν.real univ := by
    simpa only [mgf_zero'] using congrFun h 0
  rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
    ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, hm]

/-- Entire real Laplace integrability and equality of the real transforms imply
literal equality of the complex transforms, including on the imaginary axis. -/
theorem complexMGF_eq_of_mgf_eq
    (hX : ∀ t : ℝ, Integrable (fun a ↦ Real.exp (t * X a)) μ)
    (h : mgf X μ = mgf Y ν) : complexMGF X μ = complexMGF Y ν := by
  have hdomain : integrableExpSet X μ = univ := by
    ext t
    simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
    exact hX t
  have he := eqOn_complexMGF_of_mgf' h (measure_zero_iff_of_mgf_eq h)
  funext z
  apply he
  simp only [hdomain, interior_univ, mem_ofPred_eq, mem_univ]

/-- Finite real-valued laws are determined by an everywhere-integrable Laplace
transform; no probability normalization or nonzero-mass premise is imposed. -/
theorem map_eq_of_mgf_eq (hmX : AEMeasurable X μ) (hmY : AEMeasurable Y ν)
    (hX : ∀ t : ℝ, Integrable (fun a ↦ Real.exp (t * X a)) μ)
    (h : mgf X μ = mgf Y ν) : μ.map X = ν.map Y :=
  Measure.ext_of_complexMGF_eq hmX hmY (complexMGF_eq_of_mgf_eq hX h)

/-- The same uniqueness statement in terms of the literal real Laplace integrals. -/
theorem map_eq_of_integral_exp_eq (hmX : AEMeasurable X μ) (hmY : AEMeasurable Y ν)
    (hX : ∀ t : ℝ, Integrable (fun a ↦ Real.exp (t * X a)) μ)
    (h : ∀ t : ℝ, (∫ a, Real.exp (t * X a) ∂μ) =
      ∫ b, Real.exp (t * Y b) ∂ν) : μ.map X = ν.map Y := by
  apply map_eq_of_mgf_eq hmX hmY hX
  funext t
  exact h t

/-- Finite positive measures on the real line are determined by their Laplace integrals. -/
theorem eq_of_integral_exp_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * x)) μ)
    (h : ∀ t : ℝ, (∫ x, Real.exp (t * x) ∂μ) = ∫ x, Real.exp (t * x) ∂ν) : μ = ν := by
  simpa only [Measure.map_id] using
    map_eq_of_integral_exp_eq aemeasurable_id aemeasurable_id hμ h

end PAM.FiniteLaplaceUniqueness
