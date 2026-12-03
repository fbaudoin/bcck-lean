module
public import BCCK.JointKernelLawFactor
public import BCCK.NonnegativeKernelOperator
public import BCCK.KernelAverageCongruence
public import Mathlib.MeasureTheory.Constructions.Projective

/-! # Laws of literal spatial averages from joint endpoint laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NonnegativeKernelOperatorLaw

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Fixed-coordinate a.e. equality preserves the full product law of measurable families. -/
theorem map_eq_of_coordinate_ae {E : Type*} [MeasurableSpace E]
    (f g : Ω → I → E) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ i, (fun ω ↦ f ω i) =ᵐ[P] fun ω ↦ g ω i) :
    P.map f = P.map g := by
  apply IsProjectiveLimit.unique (P := fun s : Finset I ↦ P.map (fun ω (i : s) ↦ f ω i))
  · intro s
    rw [Measure.map_map (Finset.measurable_restrict s) hf]
    rfl
  · intro s
    rw [Measure.map_map (Finset.measurable_restrict s) hg]
    exact Measure.map_congr ((ae_all_iff.mpr (fun i : s ↦ (h i).symm)).mono
      (fun _ he ↦ funext he))

/-- Actual extended spatial operators are unchanged in product law by fixed-pair versions. -/
theorem congr (K L : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K) (hL : Measurable L)
    (he : ∀ x y, (fun ω ↦ K ((x,y),ω)) =ᵐ[P] fun ω ↦ L ((x,y),ω))
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ NonnegativeKernelOperator.apply μ K (f i) (x i,ω))
      (fun ω i ↦ NonnegativeKernelOperator.apply μ L (f i) (x i,ω)) P P := by
  have hK' : Measurable (fun ω i ↦ NonnegativeKernelOperator.apply μ K (f i) (x i,ω)) :=
    Measurable.of_eval fun i ↦ (NonnegativeKernelOperator.measurable_apply μ K hK (f i) (hf i)).comp
      (measurable_const.prodMk measurable_id)
  have hL' : Measurable (fun ω i ↦ NonnegativeKernelOperator.apply μ L (f i) (x i,ω)) :=
    Measurable.of_eval fun i ↦ (NonnegativeKernelOperator.measurable_apply μ L hL (f i) (hf i)).comp
      (measurable_const.prodMk measurable_id)
  refine ⟨hK'.aemeasurable,hL'.aemeasurable,map_eq_of_coordinate_ae P _ _ hK' hL' ?_⟩
  intro i
  exact KernelAverageCongruence.average_ae μ P K L hK hL (x i) (he (x i)) (fun q ↦ f i q.1)

private def clip (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (max 0 r)

private theorem measurable_clip : Measurable clip :=
  (measurable_const.max measurable_id).ennreal_ofReal

/-- The two literal nonnegative operators have the same joint law for every
family of measurable profiles and fixed endpoints. -/
theorem of_joint_slices (F G : (X × X) × Ω → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hLaw : IdentDistrib (fun ω b ↦ F (b,ω)) (fun ω b ↦ G (b,ω)) P P)
    (u v : X × X → Lp ℝ 2 P) (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (hFu : ∀ b, (fun ω ↦ F (b,ω)) =ᵐ[P] u b)
    (hGv : ∀ b, (fun ω ↦ G (b,ω)) =ᵐ[P] v b)
    (f : I → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (x : I → X) :
    IdentDistrib
      (fun ω i ↦ NonnegativeKernelOperator.apply μ (fun q ↦ ENNReal.ofReal (max 0 (F q)))
        (f i) (x i,ω))
      (fun ω i ↦ NonnegativeKernelOperator.apply μ (fun q ↦ ENNReal.ofReal (max 0 (G q)))
        (f i) (x i,ω)) P P := by
  obtain ⟨K,hK,hKF,hKG⟩ :=
    JointKernelLawFactor.exists_factor P F G hF hG hLaw u v hu hv hFu hGv
  let L := fun ω b ↦ F (b,ω)
  let R := fun ω b ↦ G (b,ω)
  let A₁ : (X × X) × Ω → ℝ≥0∞ := fun q ↦ clip (K (q.1,L q.2))
  let A₂ : (X × X) × Ω → ℝ≥0∞ := fun q ↦ clip (K (q.1,R q.2))
  have hL : Measurable L := Measurable.of_eval fun b ↦ hF.comp (measurable_const.prodMk measurable_id)
  have hR : Measurable R := Measurable.of_eval fun b ↦ hG.comp (measurable_const.prodMk measurable_id)
  have hA₁ : Measurable A₁ :=
    measurable_clip.comp (hK.comp (measurable_fst.prodMk (hL.comp measurable_snd)))
  have hA₂ : Measurable A₂ :=
    measurable_clip.comp (hK.comp (measurable_fst.prodMk (hR.comp measurable_snd)))
  let Op : ((X × X) → ℝ) → I → ℝ≥0∞ := fun z i ↦
    NonnegativeKernelOperator.apply μ (clip ∘ K) (f i) (x i,z)
  have hOp : Measurable Op :=
    Measurable.of_eval fun i ↦
      (NonnegativeKernelOperator.measurable_apply μ (clip ∘ K) (measurable_clip.comp hK) (f i) (hf i)).comp
        (measurable_const.prodMk measurable_id)
  have hmid := hLaw.comp hOp
  change IdentDistrib
    (fun ω i ↦ NonnegativeKernelOperator.apply μ A₁ (f i) (x i,ω))
    (fun ω i ↦ NonnegativeKernelOperator.apply μ A₂ (f i) (x i,ω)) P P at hmid
  exact (congr μ P _ A₁ (measurable_clip.comp hF) hA₁
    (fun a b ↦ (hKF (a,b)).symm.mono (fun _ h ↦ congrArg clip h)) f hf x).trans
      (hmid.trans (congr μ P A₂ _ hA₂ (measurable_clip.comp hG)
        (fun a b ↦ (hKG (a,b)).mono (fun _ h ↦ congrArg clip h)) f hf x))

end BCCK.NonnegativeKernelOperatorLaw
