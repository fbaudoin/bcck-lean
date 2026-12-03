module
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Actual Gaussian L² membership from polynomial growth

Genuine Gaussian norm moments give scalar and vector-valued L² membership,
including degenerate laws on the original probability space. No integrability
or bounded random-variable premise replaces polynomial growth.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.GaussianPolynomialLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- Every measurable scalar polynomial-growth function is genuinely Gaussian-integrable. -/
theorem integrable_of_growth (μ : Measure E) [IsGaussian μ] (f : E → ℝ)
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (k : ℕ)
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) : Integrable f μ := by
  have hn : MemLp (fun x : E ↦ 1 + ‖x‖) (k : ℝ≥0∞) μ :=
    (memLp_const (1 : ℝ)).add ((IsGaussian.memLp_id μ k (by simp)).norm)
  have hi : Integrable (fun x : E ↦ (1 + ‖x‖) ^ k) μ := by
    convert hn.integrable_norm_pow' using 1
    ext x
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
  exact (hi.const_mul C).mono' hf (Filter.Eventually.of_forall hb)

/-- Continuous vector-valued polynomial growth gives actual Gaussian L² membership,
without a separability assumption on the vector target. -/
theorem memLp_two_of_growth {F : Type*} [NormedAddCommGroup F]
    (μ : Measure E) [IsGaussian μ] (f : E → F) (hf : Continuous f)
    (C : ℝ) (k : ℕ) (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply integrable_of_growth μ (fun x ↦ ‖f x‖ ^ 2)
    (hf.norm.pow 2).aestronglyMeasurable (C ^ 2) (k * 2)
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖f x‖ ^ 2 ≤ (C * (1 + ‖x‖) ^ k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    _ = _ := by rw [mul_pow, ← pow_mul]

/-- A genuine original Gaussian random vector gives actual polynomial-growth
vector fields in original L²; no change of sample space or law is made. -/
theorem memLp_two_of_gaussianLaw {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {P : Measure Ω} (X : Ω → E) (hX : HasGaussianLaw X P)
    (f : E → F) (hf : Continuous f) (C : ℝ) (k : ℕ)
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k) : MemLp (fun ω ↦ f (X ω)) 2 P := by
  let : IsGaussian (P.map X) := hX.isGaussian_map
  exact (memLp_two_of_growth (P.map X) f hf C k hb).comp_of_map hX.aemeasurable

end BCCK.GaussianPolynomialLp
