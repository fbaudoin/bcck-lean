module

public import BCCK.CoarserHilbertSections
public import BCCK.AdmissibleJointCorrespondence

/-! # Actual past measurability of covariance-completion fields

Original adapted scalar sections give a.e. coarser-measurable signed potentials.
Only the original full spatial admissible class is used: pathwise absolute row
convergence is derived, without assuming expected absolute convergence. Actual
joint representatives then recover coarser measurability in the Hilbert space.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace BCCK.AdmissiblePastMeasurability

variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (P : Measure Ω) [IsFiniteMeasure P]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

include hK
/-- Full admissibility and original adapted scalar sections give genuine coarser potential sections. -/
theorem potential_sections (Φ : Ω × X → ℝ) (hΦ : Measurable Φ)
    (hadm : ∀ᵐ ω ∂P, AdmissibleTests.Admissible μ K (fun x ↦ Φ (ω, x)))
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (ha : ∀ᵐ x ∂μ, AEStronglyMeasurable[σ] (fun ω ↦ Φ (ω, x)) P) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable[σ]
      (fun ω ↦ AdmissibleJointFields.physical μ (K := K) Φ (ω, x)) P := by
  let : MeasurableSpace Ω := mΩ
  have hm : Measurable (fun q : (Ω × X) × X ↦
      K q.1.2 q.2 * ENNReal.ofReal |Φ (q.1.1, q.2)|) :=
    (hK.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      ((hΦ.comp (measurable_fst.fst.prodMk measurable_snd)).norm.ennreal_ofReal)
  have hfinite : MeasurableSet {q : Ω × X |
      AdmissibleTests.absolutePotential μ K (fun y ↦ Φ (q.1, y)) q.2 < ∞} :=
    measurableSet_lt hm.lintegral_prod_right' measurable_const
  have hrow : ∀ᵐ ω ∂P, ∀ᵐ x ∂μ,
      AdmissibleTests.absolutePotential μ K (fun y ↦ Φ (ω, y)) x < ∞ := by
    filter_upwards [hadm] with ω hω
    exact AdmissibleTests.absolutePotential_ae_lt_top μ hK hω
  have hswap := (Measure.ae_ae_comm hfinite).mp hrow
  filter_upwards [hswap] with x hx
  refine CoarserScalarIntegral.aestronglyMeasurable μ P
    (fun q : X × Ω ↦ (K x q.1).toReal * Φ (q.2, q.1)) ?_ σ hσ ?_ ?_
  · exact ((hK.ennreal_toReal.comp (measurable_const.prodMk measurable_fst)).mul
      (hΦ.comp measurable_swap))
  · filter_upwards [ha] with y hy
    simpa only [Pi.mul_apply, id_eq] using
      ((continuous_const : Continuous (fun _ : ℝ ↦ (K x y).toReal)).mul
        continuous_id).comp_aestronglyMeasurable hy
  · filter_upwards [hx] with ω hω
    exact AdmissiblePotential.integrable_row μ hK
      (hΦ.comp (measurable_const.prodMk measurable_id)) hω

/-- The exact original covariance-class field is coarser strongly measurable when its scalar tests are. -/
theorem field (Φ : Ω × X → ℝ) (hΦ : Measurable Φ)
    (g : Lp (AdmissibleJointFields.Hilbert μ hK) 2 P)
    (hg : AdmissibleJointCorrespondence.Realizes P μ hK Φ g)
    (σ : MeasurableSpace Ω) (hσ : σ ≤ mΩ)
    (ha : ∀ᵐ x ∂μ, AEStronglyMeasurable[σ] (fun ω ↦ Φ (ω, x)) P) :
    AEStronglyMeasurable[σ] (g : Ω → AdmissibleJointFields.Hilbert μ hK) P := by
  let : MeasurableSpace Ω := mΩ
  have hp := AdmissibleJointCorrespondence.physical_eq_product P μ hK hΦ hg
  have hs := NestedL2Sections.hilbert_sections P μ (AdmissibleJointFields.spatial μ hK) g
  have hsections : ∀ᵐ ω ∂P,
      (fun x ↦ AdmissibleJointFields.physical μ (K := K) Φ (ω, x)) =ᵐ[μ]
        (AdmissibleJointFields.spatial μ hK (g ω) : X → ℝ) := by
    filter_upwards [Measure.ae_ae_eq_curry_of_prod hp, hs] with ω hω hsω
    exact hω.trans hsω
  exact CoarserHilbertSections.aestronglyMeasurable μ P (AdmissibleJointFields.spatial μ hK)
    g (Lp.memLp g) (AdmissibleJointFields.physical μ (K := K) Φ)
    (AdmissibleJointFields.measurable_physical μ hK hΦ) hsections σ hσ
    (potential_sections μ P hK Φ hΦ
      (AdmissibleJointCorrespondence.admissible_of_realizes P μ hK hg) σ hσ ha)

end BCCK.AdmissiblePastMeasurability
