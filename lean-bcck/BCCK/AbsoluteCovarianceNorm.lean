module
public import BCCK.CovariancePairing

/-! # Actual full absolute covariance energy and completed squared norm -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.AbsoluteCovarianceNorm

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

omit [SFinite μ] in
/-- Taking a literal absolute value preserves the full absolute covariance energy. -/
theorem energy_abs (f : X → ℝ) :
    AdmissibleTests.energy μ K (fun x ↦ |f x|) = AdmissibleTests.energy μ K f := by
  simp only [AdmissibleTests.energy,abs_abs]

include hK in
/-- Nonnegative original tests have exact full energy equal to their completed squared norm. -/
theorem energy_eq (f : AdmissibleTests.space μ hK) (hn : ∀ x, 0 ≤ (f : X → ℝ) x) :
    AdmissibleTests.energy μ K f =
      ENNReal.ofReal (‖SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f‖ ^ 2) := by
  let W := CovariancePairing.absoluteCovariance μ K f f
  let F := CovariancePairing.covarianceIntegrand μ K f f
  have hm : Measurable W :=
    CovariancePairing.measurable_absoluteCovariance μ hK f.property.1 f.property.1
  have he : (∫⁻ q, W q ∂μ.prod μ) = AdmissibleTests.energy μ K f :=
    CovariancePairing.lintegral_absoluteCovariance μ hK f.property.1 f.property.1
  have hW : ∀ᵐ q ∂μ.prod μ, W q < ∞ :=
    ae_lt_top hm (he.trans_ne f.property.2.ne)
  have hE : ∀ q : X × X, (W q).toReal = F q := by
    intro q
    simp only [W,F,CovariancePairing.absoluteCovariance,CovariancePairing.covarianceIntegrand,
      ENNReal.toReal_mul,abs_of_nonneg (hn _),ENNReal.toReal_ofReal (hn _)]
  have hh : (∫ q, F q ∂μ.prod μ) = (AdmissibleTests.energy μ K f).toReal := by
    simp_rw [← hE]
    rw [integral_toReal hm.aemeasurable hW,he]
  have hnorm : ‖SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f‖ ^ 2 =
      ∫ q, F q ∂μ.prod μ := by
    rw [← real_inner_self_eq_norm_sq, CovariancePairing.inner_embed_covariance,
      integral_prod _ (CovariancePairing.integrable_covarianceIntegrand μ hK f.property f.property)]
    rfl
  rw [hnorm,hh,ENNReal.ofReal_toReal f.property.2.ne]

end BCCK.AbsoluteCovarianceNorm
