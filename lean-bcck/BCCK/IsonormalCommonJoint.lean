module
public import BCCK.IsonormalCommonLaw
public import BCCK.JointLpVersion

/-! # Common joint representatives of the original same-law chaos pairs -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IsonormalCommonJoint
open IsonormalCommonLaw

variable {A H Ω : Type*} [MeasurableSpace A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)

local notation "V" => TemporalNoise.Space H
local notation "D'" => IsonormalTimeTransport.data D e

/-- Strongly measurable original chaos pairs use one jointly measurable coordinate representative. -/
theorem exists_representative (u v : A → Lp ℝ 2 P) (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (h : ∀ a, (u a,v a) ∈ space D e) :
    ∃ G : A × (V → ℝ) → ℝ, Measurable G ∧ ∀ a,
      ((fun ω ↦ G (a,observe D ω)) =ᵐ[P] u a) ∧
      ((fun ω ↦ G (a,observe D' ω)) =ᵐ[P] v a) := by
  let J := (pair D e).equivRange
  let r := fun a : A ↦ (⟨(u a,v a),h a⟩ : space D e)
  let w := fun a : A ↦ J.symm (r a)
  have hprod : StronglyMeasurable (fun a ↦ (u a,v a)) := hu.prodMk hv
  have hr : StronglyMeasurable r := by
    borelize (Lp ℝ 2 P × Lp ℝ 2 P)
    apply stronglyMeasurable_iff_measurable_separable.mpr
    refine ⟨hprod.measurable.subtype_mk,?_⟩
    have he : Isometry (Subtype.val : space D e → Lp ℝ 2 P × Lp ℝ 2 P) :=
      isometry_subtype_coe
    apply (he.isEmbedding.isSeparable_preimage hprod.isSeparable_range).mono
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  have hw : StronglyMeasurable w := J.symm.continuous.comp_stronglyMeasurable hr
  let G := JointLpVersion.version (law D) w hw
  refine ⟨G,JointLpVersion.measurable_version (law D) w hw,?_⟩
  intro a
  have hg := JointLpVersion.version_ae (law D) w hw a
  have he : pair D e (w a) = (u a,v a) :=
    congrArg Subtype.val (J.apply_symm_apply (r a))
  have hL : pullLeft D (w a) = u a := congrArg Prod.fst he
  have hR : pullRight D e (w a) = v a := congrArg Prod.snd he
  constructor
  · rw [← hL]
    exact (((measurePreserving_left D).quasiMeasurePreserving.ae_eq_comp hg).trans
      (Lp.coeFn_compMeasurePreserving _ (measurePreserving_left D)).symm)
  · rw [← hR]
    exact (((measurePreserving_right D e).quasiMeasurePreserving.ae_eq_comp hg).trans
      (Lp.coeFn_compMeasurePreserving _ (measurePreserving_right D e)).symm)

/-- On both original samples the common profile represents the actual random class modulo ν. -/
theorem exists_ae_sections (ν : Measure A) [SFinite ν]
    (u v : A → Lp ℝ 2 P) (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (h : ∀ a, (u a,v a) ∈ space D e) (f g : A × Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfu : ∀ a, (fun ω ↦ f (a,ω)) =ᵐ[P] u a)
    (hgv : ∀ a, (fun ω ↦ g (a,ω)) =ᵐ[P] v a) :
    ∃ G : A × (V → ℝ) → ℝ, Measurable G ∧
      (∀ᵐ ω ∂P, (fun a ↦ f (a,ω)) =ᵐ[ν] (fun a ↦ G (a,observe D ω))) ∧
      (∀ᵐ ω ∂P, (fun a ↦ g (a,ω)) =ᵐ[ν] (fun a ↦ G (a,observe D' ω))) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨G,hG,hrep⟩ := exists_representative D e u v hu hv h
  refine ⟨G,hG,?_,?_⟩
  · have hm := measurableSet_eq_fun hf
      (hG.comp (measurable_fst.prodMk ((measurable_observe D).comp measurable_snd)))
    exact (Measure.ae_ae_comm hm).mp (ae_of_all ν (fun a ↦ (hfu a).trans (hrep a).1.symm))
  · have hm := measurableSet_eq_fun hg
      (hG.comp (measurable_fst.prodMk ((measurable_observe D').comp measurable_snd)))
    exact (Measure.ae_ae_comm hm).mp (ae_of_all ν (fun a ↦ (hgv a).trans (hrep a).2.symm))

end BCCK.IsonormalCommonJoint
