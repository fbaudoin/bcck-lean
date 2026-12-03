module
public import BCCK.AdmissibleJointCorrespondence

/-! # Sufficient integrated absolute-energy criteria for actual joint fields

Joint measurability makes the literal extended covariance energy measurable.
Finite integrated absolute energy gives a.e. full spatial admissibility and
actual signed-potential product L², hence the actual realized Bochner field.
This is a sufficient adapter; the weaker signed-potential/Realizes core is unchanged.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.JointCovarianceEnergy
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K))

include hK
/-- Joint scalar measurability implies measurability of the actual full absolute covariance energy. -/
theorem measurable_section_energy {Φ : A × X → ℝ} (hΦ : Measurable Φ) :
    Measurable (fun a => AdmissibleTests.energy μ K (fun x => Φ (a, x))) := by
  have hm : Measurable (fun q : (A × X) × X =>
      ENNReal.ofReal |Φ (q.1.1, q.1.2)| * ENNReal.ofReal |Φ (q.1.1, q.2)| *
        AdmissibleTests.covariance μ K q.1.2 q.2) :=
    (((hΦ.comp measurable_fst).norm.ennreal_ofReal).mul
      ((hΦ.comp (measurable_fst.fst.prodMk measurable_snd)).norm.ennreal_ofReal)).mul
      ((AdmissibleTests.measurable_covariance μ hK).comp (measurable_fst.snd.prodMk measurable_snd))
  exact hm.lintegral_prod_right'.lintegral_prod_right'

/-- Finite actual integrated absolute energy gives a.e. original full-class admissibility. -/
theorem admissible_ae (ν : Measure A) {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) Φ < ∞) :
    ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x => Φ (a, x)) := by
  filter_upwards [ae_lt_top (measurable_section_energy μ hK hΦ) hfin.ne] with a ha
  exact ⟨hΦ.comp (measurable_const.prodMk measurable_id), ha⟩

section SigmaFinite
variable (ν : Measure A) [SigmaFinite ν] [SigmaFinite μ]

omit [SigmaFinite ν] in
/-- The sufficient energy adapter discharges both core premises without narrowing the original class. -/
theorem membership_of_energy {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) Φ < ∞) :
    (∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x => Φ (a, x))) ∧
      MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (ν.prod μ) :=
  ⟨admissible_ae μ hK ν hΦ hfin, AdmissibleJointFields.memLp_physical ν μ hK hΦ hfin⟩

/-- The actual field recovered by the sufficient energy adapter has the original spatial covariance classes. -/
theorem realizes_fieldOfEnergy {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) Φ < ∞) :
    AdmissibleJointCorrespondence.Realizes ν μ hK Φ
      (AdmissibleJointFields.fieldOfEnergy ν μ hK Φ hΦ hfin) :=
  AdmissibleJointFields.field_sections ν μ hK
    (AdmissibleJointFields.memLp_physical ν μ hK hΦ hfin) (admissible_ae μ hK ν hΦ hfin)

/-- Its actual product realization is the literal original signed potential a.e. -/
theorem physical_fieldOfEnergy_ae {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy ν μ (K := K) Φ < ∞) :
    AdmissibleJointFields.physical μ (K := K) Φ =ᵐ[ν.prod μ]
      HilbertFieldRealization.product ν μ (AdmissibleJointFields.spatial μ hK)
        (AdmissibleJointFields.fieldOfEnergy ν μ hK Φ hΦ hfin) :=
  AdmissibleJointCorrespondence.physical_eq_product ν μ hK hΦ
    (realizes_fieldOfEnergy μ hK ν hΦ hfin)

end SigmaFinite

/-- Genuine Tonelli expresses original product-measure energy in expected temporal order. -/
theorem energy_prod {B : Type*} [MeasurableSpace B] (ν : Measure A) (ρ : Measure B)
    [SFinite ν] [SFinite ρ] {Φ : (A × B) × X → ℝ} (hΦ : Measurable Φ) :
    AdmissibleJointFields.energy (ν.prod ρ) μ (K := K) Φ =
      ∫⁻ a, ∫⁻ b, AdmissibleTests.energy μ K (fun x => Φ ((a, b), x)) ∂ρ ∂ν :=
  lintegral_prod _ (measurable_section_energy μ hK hΦ).aemeasurable

end BCCK.JointCovarianceEnergy
