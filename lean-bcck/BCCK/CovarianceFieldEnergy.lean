module

public import BCCK.JointCovarianceEnergy
public import BCCK.AdmissibleApproximation

/-! # Actual covariance-field norm and original integrated absolute energy

The actual covariance-null Bochner field has squared Hilbert norm controlled
by its original integrated full absolute covariance energy. The proof uses
actual test sections and the original L² norm, without finite total measures
or separability premises.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.CovarianceFieldEnergy
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

include hK in
theorem norm_field_sq_le {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) Φ < ∞) :
    ENNReal.ofReal (‖AdmissibleJointFields.fieldOfEnergy ν μ hK Φ hΦ hfin‖ ^ 2) ≤
      AdmissibleJointFields.energy ν μ (K := K) Φ := by
  let U := AdmissibleJointFields.fieldOfEnergy ν μ hK Φ hΦ hfin
  have hnorm : ‖U‖ ^ 2 = ∫ a, ‖U a‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun a ↦ real_inner_self_eq_norm_sq (U a))
  have hi : Integrable (fun a ↦ ‖U a‖ ^ 2) ν := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp U).integrable_norm_rpow (by norm_num) (by norm_num)
  change ENNReal.ofReal (‖U‖ ^ 2) ≤ _
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun _ ↦ sq_nonneg _))]
  have hs := AdmissibleJointFields.field_sections ν μ hK
    (AdmissibleJointFields.memLp_physical ν μ hK hΦ hfin)
    (JointCovarianceEnergy.admissible_ae μ hK ν hΦ hfin)
  apply lintegral_mono_ae
  filter_upwards [hs] with a ha
  obtain ⟨ha, he⟩ := ha
  change ENNReal.ofReal (‖AdmissibleJointFields.field ν μ hK Φ _ a‖ ^ 2) ≤ _
  rw [he, SobolevCompletion.norm_embed_sq]
  exact (ENNReal.ofReal_le_ofReal
    (AdmissibleApproximation.norm_transform_sq_le μ hK ⟨fun x ↦ Φ (a, x), ha⟩)).trans_eq
      (ENNReal.ofReal_toReal ha.2.ne)

end BCCK.CovarianceFieldEnergy
