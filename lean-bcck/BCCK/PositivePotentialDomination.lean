module

public import BCCK.RieszSobolev

/-! # Positive domination in the actual finite-energy kernel transform

A nonnegative extended kernel yields monotonicity of the genuine signed L²
transform on nonnegative original tests. Infinite kernel values are retained;
a.e. absolute convergence is derived from their actual finite energies.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.PositivePotentialDomination

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- Nonnegative tests and literal domination imply monotonicity of the actual L² norm. -/
theorem norm_transform_le (f g : AdmissibleTests.space μ hK)
    (hf : ∀ x, 0 ≤ (f : X → ℝ) x)
    (hfg : ∀ x, (f : X → ℝ) x ≤ (g : X → ℝ) x) :
    ‖AdmissiblePotential.transform μ hK f‖ ≤ ‖AdmissiblePotential.transform μ hK g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [AdmissiblePotential.transform_ae_eq μ hK f,
    AdmissiblePotential.transform_ae_eq μ hK g,
    AdmissiblePotential.integrable_row_ae μ hK f.property,
    AdmissiblePotential.integrable_row_ae μ hK g.property] with x hxf hxg hif hig
  rw [hxf, hxg, Real.norm_eq_abs, Real.norm_eq_abs]
  have hf0 : 0 ≤ AdmissiblePotential.potential μ K f x :=
    integral_nonneg (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hf y))
  have hg0 : 0 ≤ AdmissiblePotential.potential μ K g x :=
    integral_nonneg (fun y ↦ mul_nonneg ENNReal.toReal_nonneg ((hf y).trans (hfg y)))
  rw [abs_of_nonneg hf0, abs_of_nonneg hg0]
  exact integral_mono hif hig (fun y ↦ mul_le_mul_of_nonneg_left (hfg y) ENNReal.toReal_nonneg)

end BCCK.PositivePotentialDomination

namespace BCCK.RieszPositiveDomination

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

/-- Positive domination controls the canonical covariance-null completion norm itself. -/
theorem norm_embed_le (f g : RieszSobolev.TestSpace μ γ p hp)
    (hf : ∀ x, 0 ≤ (f : X → ℝ) x)
    (hfg : ∀ x, (f : X → ℝ) x ≤ (g : X → ℝ) x) :
    ‖RieszSobolev.embed μ γ p hp f‖ ≤ ‖RieszSobolev.embed μ γ p hp g‖ := by
  rw [← (RieszSobolev.realization μ γ p hp).norm_map,
    RieszSobolev.realization_embed, ← (RieszSobolev.realization μ γ p hp).norm_map,
    RieszSobolev.realization_embed]
  exact PositivePotentialDomination.norm_transform_le μ (RieszKernel.measurable γ p hp)
    f g hf hfg

end BCCK.RieszPositiveDomination
