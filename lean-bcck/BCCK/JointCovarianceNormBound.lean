module

public import BCCK.JointCovarianceEnergy

/-! # Actual completed field norm bounded by original absolute covariance energy -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.JointCovarianceNormBound

variable {A : Type*} [MeasurableSpace A] (ν : Measure A)

/-- Literal L² norm energy on the unchanged original measure. -/
theorem norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : Lp E 2 ν) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))]
  apply lintegral_congr
  intro a
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two, enorm_eq_nnnorm]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (Φ : A × X → ℝ) (hΦ : Measurable Φ)
  (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (ν.prod μ))
  (hadm : ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x)))

include hK hΦ hadm in
/-- Weak core fields obey this bound even when the sufficient absolute energy is infinite. -/
theorem field_norm_sq_le :
    ENNReal.ofReal (‖AdmissibleJointFields.field ν μ hK Φ hphysical‖ ^ 2) ≤
      AdmissibleJointFields.energy ν μ (K := K) Φ := by
  rw [← (HilbertFieldRealization.product ν μ (AdmissibleJointFields.spatial μ hK)).norm_map
    (AdmissibleJointFields.field ν μ hK Φ hphysical),
    AdmissibleJointFields.field_realization ν μ hK hphysical hadm, norm_sq]
  have he : (∫⁻ q, ‖hphysical.toLp (AdmissibleJointFields.physical μ (K := K) Φ) q‖ₑ ^ (2 : ℝ)
      ∂ν.prod μ) = ∫⁻ q, ‖AdmissibleJointFields.physical μ (K := K) Φ q‖ₑ ^ (2 : ℝ) ∂ν.prod μ :=
    lintegral_congr_ae (hphysical.coeFn_toLp.mono (fun _ h ↦ congrArg (fun r : ℝ ↦ ‖r‖ₑ ^ (2 : ℝ)) h))
  rw [he, lintegral_prod _ ((AdmissibleJointFields.measurable_physical μ hK hΦ).enorm.pow_const _).aemeasurable]
  apply lintegral_mono
  intro a
  dsimp only
  have hfa : Measurable (fun x ↦ Φ (a, x)) :=
    hΦ.comp (measurable_const.prodMk measurable_id)
  rw [AdmissibleTests.energy_eq_square μ hK hfa]
  apply lintegral_mono
  intro x
  simpa only [AdmissibleJointFields.physical, ENNReal.rpow_two] using
    pow_le_pow_left' (AdmissiblePotential.enorm_potential_le μ
      (K := K) (f := fun y ↦ Φ (a, y)) x) 2

end BCCK.JointCovarianceNormBound
