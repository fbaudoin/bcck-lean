module

public import BCCK.HilbertFieldRange
public import BCCK.CovariancePairing

/-! # Joint measurable full-test fields in the actual covariance completion

A joint measurable field with a.e. admissible spatial sections and a genuinely square-integrable
signed potential defines an actual Bochner-L² field in the
covariance-null completion. Hilbert-valued measurability is derived, not assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.AdmissibleJointFields
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- Actual joint signed potential of the original scalar test field. -/
def physical (Φ : A × X → ℝ) (q : A × X) : ℝ :=
  AdmissiblePotential.potential μ K (fun y ↦ Φ (q.1, y)) q.2

include hK
/-- Joint measurability follows from the literal kernel integral on the original measure. -/
theorem measurable_physical {Φ : A × X → ℝ} (hΦ : Measurable Φ) :
    Measurable (physical μ (K := K) Φ) := by
  have hm : Measurable (fun z : (A × X) × X ↦
      (K z.1.2 z.2).toReal * Φ (z.1.1, z.2)) :=
    ((hK.comp (measurable_fst.snd.prodMk measurable_snd)).ennreal_toReal).mul
      (hΦ.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- The source-shaped integrated absolute covariance energy on the full original class. -/
def energy (Φ : A × X → ℝ) : ℝ≥0∞ :=
  ∫⁻ a, AdmissibleTests.energy μ K (fun x ↦ Φ (a, x)) ∂ν

omit [SigmaFinite ν] in
/-- Finite integrated covariance energy gives genuine scalar product-L² membership. -/
theorem memLp_physical {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    (hfin : energy ν μ (K := K) Φ < ∞) :
    MemLp (physical μ (K := K) Φ) 2 (ν.prod μ) := by
  have hm := measurable_physical μ hK hΦ
  change eLpNorm (physical μ (K := K) Φ) 2 (ν.prod μ) < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  have hb : (∫⁻ q, ‖physical μ (K := K) Φ q‖ₑ ^ (2 : ℝ) ∂ν.prod μ) ≤
      energy ν μ (K := K) Φ := by
    rw [lintegral_prod _ (hm.enorm.pow_const _).aemeasurable]
    apply lintegral_mono
    intro a
    dsimp only
    have hfa : Measurable (fun x ↦ Φ (a, x)) :=
      hΦ.comp (measurable_const.prodMk measurable_id)
    rw [AdmissibleTests.energy_eq_square μ hK hfa]
    apply lintegral_mono
    intro x
    simpa only [physical, ENNReal.rpow_two] using
      pow_le_pow_left' (AdmissiblePotential.enorm_potential_le μ
        (K := K) (f := fun y ↦ Φ (a, y)) x) 2
  simpa only [ENNReal.toReal_ofNat] using hb.trans_lt hfin

/-- The actual covariance-null Hilbert completion of all finite-energy tests. -/
abbrev Hilbert := SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)

/-- Its actual spatial signed-potential realization, rather than a supplied surrogate map. -/
def spatial : Hilbert μ hK →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  SobolevCompletion.realization (AdmissiblePotential.transform μ hK)

/-- The actual Bochner field recovered from a genuinely square-integrable signed potential.
No integrated absolute-energy hypothesis is imposed by this core construction. -/
def field (Φ : A × X → ℝ) (hphysical : MemLp (physical μ (K := K) Φ) 2 (ν.prod μ)) :
    Lp (Hilbert μ hK) 2 ν :=
  HilbertFieldRange.recover ν μ (spatial μ hK) (hphysical.toLp (physical μ (K := K) Φ))

/-- Original a.e. admissible spatial tests put the joint potential in the genuine temporal image. -/
theorem field_realization {Φ : A × X → ℝ}
    (hphysical : MemLp (physical μ (K := K) Φ) 2 (ν.prod μ))
    (hadm : ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x))) :
    HilbertFieldRealization.product ν μ (spatial μ hK) (field ν μ hK Φ hphysical) =
      hphysical.toLp (physical μ (K := K) Φ) := by
  apply HilbertFieldRange.product_recover
  have he := Measure.ae_ae_eq_curry_of_prod hphysical.coeFn_toLp
  filter_upwards [hadm, he] with a ha hea
  let f : AdmissibleTests.space μ hK := ⟨fun x ↦ Φ (a, x), ha⟩
  refine ⟨SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f, ?_⟩
  have hs : spatial μ hK (SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f) =
      AdmissiblePotential.transform μ hK f :=
    SobolevCompletion.realization_embed (AdmissiblePotential.transform μ hK) f
  rw [hs]
  exact hea.trans (AdmissiblePotential.transform_ae_eq μ hK f).symm

/-- Chosen actual product representatives equal the original joint signed potential a.e. -/
theorem field_physical_ae {Φ : A × X → ℝ}
    (hphysical : MemLp (physical μ (K := K) Φ) 2 (ν.prod μ))
    (hadm : ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x))) :
    (HilbertFieldRealization.product ν μ (spatial μ hK) (field ν μ hK Φ hphysical) :
      A × X → ℝ) =ᵐ[ν.prod μ] physical μ (K := K) Φ := by
  rw [field_realization ν μ hK hphysical hadm]
  exact hphysical.coeFn_toLp

/-- The actual Bochner field equals the original spatial covariance classes a.e.,
without assuming that those raw classes form a Hilbert-measurable map. -/
theorem field_sections {Φ : A × X → ℝ}
    (hphysical : MemLp (physical μ (K := K) Φ) 2 (ν.prod μ))
    (hadm : ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x))) :
    ∀ᵐ a ∂ν, ∃ ha : AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x)),
      field ν μ hK Φ hphysical a =
        SobolevCompletion.embed (AdmissiblePotential.transform μ hK) ⟨fun x ↦ Φ (a, x), ha⟩ := by
  have hs := NestedL2Sections.hilbert_sections ν μ (spatial μ hK) (field ν μ hK Φ hphysical)
  have hp := Measure.ae_ae_eq_curry_of_prod (field_physical_ae ν μ hK hphysical hadm)
  filter_upwards [hs, hp, hadm] with a hsa hpa ha
  refine ⟨ha, (spatial μ hK).injective ?_⟩
  let f : AdmissibleTests.space μ hK := ⟨fun x ↦ Φ (a, x), ha⟩
  have he : spatial μ hK (SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f) =
      AdmissiblePotential.transform μ hK f :=
    SobolevCompletion.realization_embed (AdmissiblePotential.transform μ hK) f
  rw [he]
  apply Lp.ext
  exact hsa.symm.trans (hpa.trans (AdmissiblePotential.transform_ae_eq μ hK f).symm)

/-- The exact temporal covariance pairing for all such actual full-test fields. -/
theorem inner_fields {Φ Ψ : A × X → ℝ}
    (hΦ : MemLp (physical μ (K := K) Φ) 2 (ν.prod μ))
    (hΨ : MemLp (physical μ (K := K) Ψ) 2 (ν.prod μ))
    (hadmΦ : ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x)))
    (hadmΨ : ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Ψ (a, x))) :
    inner ℝ (field ν μ hK Φ hΦ) (field ν μ hK Ψ hΨ) =
      ∫ a, ∫ y, ∫ z, Φ (a, y) * Ψ (a, z) *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_sections ν μ hK hΦ hadmΦ,
    field_sections ν μ hK hΨ hadmΨ] with a ha hb
  obtain ⟨hfa, hefa⟩ := ha
  obtain ⟨hga, hega⟩ := hb
  rw [hefa, hega, SobolevCompletion.inner_embed]
  exact CovariancePairing.inner_transform μ hK ⟨fun x ↦ Φ (a, x), hfa⟩
    ⟨fun x ↦ Ψ (a, x), hga⟩

/-- Finite integrated absolute energy is a sufficient adapter to the full core field construction. -/
def fieldOfEnergy (Φ : A × X → ℝ) (hΦ : Measurable Φ)
    (hfin : energy ν μ (K := K) Φ < ∞) : Lp (Hilbert μ hK) 2 ν :=
  field ν μ hK Φ (memLp_physical ν μ hK hΦ hfin)

end BCCK.AdmissibleJointFields
