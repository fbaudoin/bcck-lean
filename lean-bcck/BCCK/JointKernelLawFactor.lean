module
public import BCCK.JointLpVersion
public import Mathlib.Probability.IdentDistrib

/-! # Joint representatives on a common coordinate law -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.JointKernelLawFactor

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  (P : Measure Ω) (F G : A × Ω → ℝ)

/-- The common product-coordinate law has a jointly measurable evaluation version
for the sampled parameter families. -/
theorem exists_factor
    (hF : Measurable F) (hG : Measurable G)
    (hLaw : IdentDistrib (fun ω a ↦ F (a,ω)) (fun ω a ↦ G (a,ω)) P P)
    (u v : A → Lp ℝ 2 P) (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (hFu : ∀ a, (fun ω ↦ F (a,ω)) =ᵐ[P] u a)
    (hGv : ∀ a, (fun ω ↦ G (a,ω)) =ᵐ[P] v a) :
    ∃ K : A × (A → ℝ) → ℝ, Measurable K ∧
      (∀ a, (fun ω ↦ K (a, fun j ↦ F (j,ω))) =ᵐ[P] fun ω ↦ F (a,ω)) ∧
      (∀ a, (fun ω ↦ K (a, fun j ↦ G (j,ω))) =ᵐ[P] fun ω ↦ G (a,ω)) := by
  let L := fun ω a ↦ F (a,ω)
  let R := fun ω a ↦ G (a,ω)
  let Q := P.map L
  have hfix (a : A) : Measurable (fun ω : Ω ↦ (a,ω)) :=
    measurable_const.prodMk measurable_id
  have hL : MeasurePreserving L P Q := by
    refine ⟨?_, rfl⟩
    exact Measurable.of_eval fun a ↦ hF.comp (hfix a)
  have hR : MeasurePreserving R P Q := by
    refine ⟨?_, hLaw.map_eq.symm⟩
    exact Measurable.of_eval fun a ↦ hG.comp (hfix a)
  let eL := Lp.compMeasurePreservingₗᵢ ℝ L hL (p := (2:ℝ≥0∞)) (E := ℝ)
  let eR := Lp.compMeasurePreservingₗᵢ ℝ R hR (p := (2:ℝ≥0∞)) (E := ℝ)
  let e : Lp ℝ 2 Q →ₗᵢ[ℝ] (Lp ℝ 2 P × Lp ℝ 2 P) :=
    { toLinearMap := eL.toLinearMap.prod eR.toLinearMap
      norm_map' z := by
        change max ‖eL z‖ ‖eR z‖ = ‖z‖
        rw [eL.norm_map,eR.norm_map,max_self] }
  have hpair (a : A) : ∃ z : Lp ℝ 2 Q, e z = (u a, v a) := by
    let q : (A → ℝ) → ℝ := fun f ↦ f a
    have hq : Measurable q := measurable_pi_apply a
    have hMq : MemLp q 2 Q :=
      (memLp_map_measure_iff hq.aestronglyMeasurable hL.measurable.aemeasurable).mpr
        ((Lp.memLp (u a)).ae_eq (hFu a).symm)
    let z := hMq.toLp q
    refine ⟨z, Prod.ext ?_ ?_⟩
    · change eL z = u a
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving z hL).trans
        ((hL.quasiMeasurePreserving.ae_eq_comp hMq.coeFn_toLp).trans (hFu a))
    · change eR z = v a
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving z hR).trans
        ((hR.quasiMeasurePreserving.ae_eq_comp hMq.coeFn_toLp).trans (hGv a))
  choose k hk using hpair
  have hks : StronglyMeasurable k := by
    apply (Embedding.comp_stronglyMeasurable_iff
      (g := e) (f := k) e.isometry.isEmbedding).mp
    simpa only [hk] using hu.prodMk hv
  refine ⟨JointLpVersion.version Q k hks, JointLpVersion.measurable_version Q k hks, ?_, ?_⟩
  · intro a
    have he := congrArg Prod.fst (hk a)
    change eL (k a) = u a at he
    exact (hL.quasiMeasurePreserving.ae_eq_comp (JointLpVersion.version_ae Q k hks a)).trans
      ((Lp.coeFn_compMeasurePreserving (k a) hL).symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 P ↦ (z : Ω → ℝ)) he)).trans (hFu a).symm))
  · intro a
    have he := congrArg Prod.snd (hk a)
    change eR (k a) = v a at he
    exact (hR.quasiMeasurePreserving.ae_eq_comp (JointLpVersion.version_ae Q k hks a)).trans
      ((Lp.coeFn_compMeasurePreserving (k a) hR).symm.trans
        ((Filter.EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 2 P ↦ (z : Ω → ℝ)) he)).trans (hGv a).symm))

end BCCK.JointKernelLawFactor
