module

public import BCCK.AdmissibleJointFields

/-! # Exact joint representatives of temporal covariance-completion classes

For joint measurable full tests, existence of a temporal completion-valued
L² class is equivalent to actual signed-potential product-L² membership.
The covariance formula also holds directly for any represented temporal classes.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.AdmissibleJointCorrespondence
open AdmissibleJointFields
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

/-- Exact spatial covariance-class interpretation of an original scalar joint representative. -/
def Realizes (Φ : A × X → ℝ) (g : Lp (Hilbert μ hK) 2 ν) : Prop :=
  ∀ᵐ a ∂ν, ∃ ha : AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x)),
    g a = SobolevCompletion.embed (AdmissiblePotential.transform μ hK) ⟨fun x ↦ Φ (a, x), ha⟩

omit [SigmaFinite ν] in
/-- Every represented temporal field has a.e. original admissible spatial sections. -/
theorem admissible_of_realizes {Φ : A × X → ℝ} {g : Lp (Hilbert μ hK) 2 ν}
    (hg : Realizes ν μ hK Φ g) :
    ∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x)) :=
  hg.mono (fun _ h ↦ by obtain ⟨ha, _⟩ := h; exact ha)

/-- The literal signed potential is the actual scalar joint image of every represented temporal class. -/
theorem physical_eq_product {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    {g : Lp (Hilbert μ hK) 2 ν} (hg : Realizes ν μ hK Φ g) :
    physical μ (K := K) Φ =ᵐ[ν.prod μ] HilbertFieldRealization.product ν μ (spatial μ hK) g := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_physical μ hK hΦ)
    (HilbertFieldRealization.measurable_product ν μ (spatial μ hK) g))).mpr
  filter_upwards [hg, NestedL2Sections.hilbert_sections ν μ (spatial μ hK) g] with a ha hsa
  obtain ⟨hfa, hefa⟩ := ha
  let f : AdmissibleTests.space μ hK := ⟨fun x ↦ Φ (a, x), hfa⟩
  have he : spatial μ hK (g a) = AdmissiblePotential.transform μ hK f := by
    rw [hefa]
    exact SobolevCompletion.realization_embed (AdmissiblePotential.transform μ hK) f
  rw [he] at hsa
  exact (AdmissiblePotential.transform_ae_eq μ hK f).symm.trans hsa.symm

/-- Actual temporal membership, rather than integrated absolute energy, gives signed-potential L². -/
theorem memLp_of_realizes {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    {g : Lp (Hilbert μ hK) 2 ν} (hg : Realizes ν μ hK Φ g) :
    MemLp (physical μ (K := K) Φ) 2 (ν.prod μ) :=
  (Lp.memLp (HilbertFieldRealization.product ν μ (spatial μ hK) g)).ae_eq
    (physical_eq_product ν μ hK hΦ hg).symm

/-- Exact equivalence between source-shaped temporal covariance classes and literal signed-potential L². -/
theorem exists_realizes_iff {Φ : A × X → ℝ} (hΦ : Measurable Φ) :
    (∃ g : Lp (Hilbert μ hK) 2 ν, Realizes ν μ hK Φ g) ↔
      (∀ᵐ a ∂ν, AdmissibleTests.Admissible μ K (fun x ↦ Φ (a, x))) ∧
        MemLp (physical μ (K := K) Φ) 2 (ν.prod μ) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨admissible_of_realizes ν μ hK hg, memLp_of_realizes ν μ hK hΦ hg⟩
  · rintro ⟨hadm, hphysical⟩
    exact ⟨field ν μ hK Φ hphysical, field_sections ν μ hK hphysical hadm⟩

/-- The actual recovered field equals any original temporal class represented by the same joint tests. -/
theorem field_eq_of_realizes {Φ : A × X → ℝ} (hΦ : Measurable Φ)
    {g : Lp (Hilbert μ hK) 2 ν} (hg : Realizes ν μ hK Φ g)
    (hphysical : MemLp (physical μ (K := K) Φ) 2 (ν.prod μ)) :
    field ν μ hK Φ hphysical = g := by
  apply (HilbertFieldRealization.product ν μ (spatial μ hK)).injective
  rw [field_realization ν μ hK hphysical (admissible_of_realizes ν μ hK hg)]
  apply Lp.ext
  exact hphysical.coeFn_toLp.trans (physical_eq_product ν μ hK hΦ hg)

omit [SigmaFinite ν] in
/-- Exact iterated covariance for arbitrary represented temporal L² classes.
No extra absolute-energy integrability in the temporal variable is imposed. -/
theorem inner_of_realizes {Φ Ψ : A × X → ℝ} {f g : Lp (Hilbert μ hK) 2 ν}
    (hf : Realizes ν μ hK Φ f) (hg : Realizes ν μ hK Ψ g) :
    inner ℝ f g = ∫ a, ∫ y, ∫ z, Φ (a, y) * Ψ (a, z) *
      (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with a ha hb
  obtain ⟨hfa, hefa⟩ := ha
  obtain ⟨hga, hega⟩ := hb
  rw [hefa, hega, SobolevCompletion.inner_embed]
  exact CovariancePairing.inner_transform μ hK ⟨fun x ↦ Φ (a, x), hfa⟩
    ⟨fun x ↦ Ψ (a, x), hga⟩

end BCCK.AdmissibleJointCorrespondence
