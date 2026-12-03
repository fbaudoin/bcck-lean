module
public import BCCK.KernelProfileLaw
public import PAM.IndependenceCompletion
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! # Joint realizations in an original completed interval sigma algebra -/

@[expose] public section
open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace BCCK.CoarserKernelProfile

variable {A Ω : Type*} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)

include hm in
/-- Pointwise original sub-sigma L² membership gives a genuinely jointly measurable version. -/
theorem exists_joint_version (F : A → Lp ℝ 2 P) (hF : StronglyMeasurable F)
    (hmF : ∀ a, AEStronglyMeasurable[m] (F a : Ω → ℝ) P) :
    ∃ g : A × Ω → ℝ, @Measurable _ _ (mA.prod m) _ g ∧
      ∀ a, (fun ω ↦ g (a,ω)) =ᵐ[P] F a := by
  let : MeasurableSpace Ω := mΩ
  let G := fun a ↦ (⟨F a,hmF a⟩ : lpMeas ℝ ℝ m 2 P)
  have hg : StronglyMeasurable G := by
    borelize (↥(Lp ℝ 2 P))
    refine stronglyMeasurable_iff_measurable_separable.mpr ⟨hF.measurable.subtype_mk,?_⟩
    have he : Isometry (Subtype.val : lpMeas ℝ ℝ m 2 P → Lp ℝ 2 P) := isometry_subtype_coe
    apply (he.isEmbedding.isSeparable_preimage hF.isSeparable_range).mono
    rintro _ ⟨a,rfl⟩
    exact ⟨a,rfl⟩
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let L := lpMeasToLpTrimLie ℝ ℝ 2 P hm
  let u := fun a ↦ L (G a)
  have hu : StronglyMeasurable u := L.continuous.comp_stronglyMeasurable hg
  let g := @JointLpVersion.version A Ω mA m (P.trim hm) u hu
  refine ⟨g,@JointLpVersion.measurable_version A Ω mA m (P.trim hm) u hu,?_⟩
  intro a
  exact (ae_eq_of_ae_eq_trim (@JointLpVersion.version_ae A Ω mA m (P.trim hm) u hu a)).trans
    (lpMeasToLpTrim_ae_eq hm (G a))

variable [MeasurableSpace.CountablyGenerated A] [SFinite P]
  (ν : Measure A) [SFinite ν] (f : A × Ω → ℝ) (hf : @Measurable _ _ (mA.prod mΩ) _ f)

include hm in
/-- The actual profile is measurable after completing the original observation sigma algebra. -/
theorem measurable_profile_augment (F : A → Lp ℝ 2 P) (hF : StronglyMeasurable F)
    (hmF : ∀ a, AEStronglyMeasurable[m] (F a : Ω → ℝ) P)
    (hrep : ∀ a, (fun ω ↦ f (a,ω)) =ᵐ[P] F a) :
    @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν))
      (PAM.IndependenceCompletion.augment m P) (borel _) (@KernelProfileLaw.profile A mA ν _ Ω mΩ f hf) := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨g,hg,hgF⟩ := exists_joint_version P m hm F hF hmF
  have hg₀ : @Measurable _ _ (mA.prod mΩ) _ g := hg.mono (MeasurableSpace.prod_mono le_rfl hm) le_rfl
  have hfg : ∀ᵐ ω ∂P, (fun a ↦ f (a,ω)) =ᵐ[ν] (fun a ↦ g (a,ω)) :=
    (Measure.ae_ae_comm (μ := ν) (ν := P)
      (p := fun a ω ↦ f (a,ω) = g (a,ω))
      (measurableSet_eq_fun hf hg₀)).mp
      (ae_of_all ν (fun a ↦ (hrep a).trans (hgF a).symm))
  have hfg' := hfg.mono (fun ω hω ↦ (@KernelProfileLaw.profile_eq_iff A mA ν _ Ω mΩ f hf Ω mΩ g hg₀ ω ω).mpr hω)
  have hgm : @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) m (borel _)
      (@KernelProfileLaw.profile A mA ν _ Ω mΩ g hg₀) := by
    let : MeasurableSpace (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) := borel _
    let : BorelSpace (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) := ⟨rfl⟩
    have hsm := @KernelProfileLaw.stronglyMeasurable_profile A mA ν _ Ω m g hg _
    have he : @KernelProfileLaw.profile A mA ν _ Ω mΩ g hg₀ = @KernelProfileLaw.profile A mA ν _ Ω m g hg := by
      funext ω
      -- The scalar section itself, its spatial measure, and its arctangent class coincide.
      rfl
    rw [he]
    exact hsm.measurable
  intro B hB
  exact ⟨_,hgm hB,hfg'.mono (fun ω hω ↦ by simp only [Set.mem_preimage,hω])⟩

omit [SFinite P] in
/-- Augmentation keeps exactly the original events modulo P-null sets. -/
theorem augment_idem : PAM.IndependenceCompletion.augment
    (PAM.IndependenceCompletion.augment m P) P = PAM.IndependenceCompletion.augment m P := by
  apply le_antisymm _ (PAM.IndependenceCompletion.le_augment _)
  rintro s ⟨t,⟨u,hu,htu⟩,hst⟩
  exact ⟨u,hu,hst.trans htu⟩

include hm in
/-- Sections in the completed original sigma algebra give a profile measurable in that same algebra. -/
theorem measurable_profile_of_augment_sections [P.IsComplete]
    (F : A → Lp ℝ 2 P) (hF : StronglyMeasurable F)
    (hmF : ∀ a, AEStronglyMeasurable[PAM.IndependenceCompletion.augment m P] (F a : Ω → ℝ) P)
    (hrep : ∀ a, (fun ω ↦ f (a,ω)) =ᵐ[P] F a) :
    @Measurable Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν))
      (PAM.IndependenceCompletion.augment m P) (borel _)
      (@KernelProfileLaw.profile A mA ν _ Ω mΩ f hf) := by
  let : MeasurableSpace Ω := mΩ
  have h := @measurable_profile_augment A Ω mA mΩ P
    (PAM.IndependenceCompletion.augment m P) (PAM.IndependenceCompletion.augment_le hm)
    _ _ ν _ f hf F hF hmF hrep
  rw [@augment_idem Ω mΩ P m] at h
  exact h

end BCCK.CoarserKernelProfile
