module
public import BCCK.KernelProfileLaw
public import BCCK.IsonormalCommonJoint

/-! # Actual spatial profile laws of original same-coordinate-law chaos pairs -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.IsonormalProfileLaw

variable {A H Ω : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)
  (ν : Measure A) [SFinite ν]

/-- Common original chaos pairs give an identical Borel law modulo the original spatial null sets. -/
theorem identDistrib (u v : A → Lp ℝ 2 P) (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (hp : ∀ a, (u a,v a) ∈ IsonormalCommonLaw.space D e)
    (f g : A × Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfu : ∀ a, (fun ω ↦ f (a,ω)) =ᵐ[P] u a)
    (hgv : ∀ a, (fun ω ↦ g (a,ω)) =ᵐ[P] v a) :
    @IdentDistrib Ω Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (KernelProfileLaw.profile ν f hf) (KernelProfileLaw.profile ν g hg) P P := by
  obtain ⟨G,hG,hfG,hgG⟩ := IsonormalCommonJoint.exists_ae_sections D e ν u v hu hv hp
    f g hf hg hfu hgv
  let L := IsonormalCommonLaw.measurePreserving_left D
  let R := IsonormalCommonLaw.measurePreserving_right D e
  exact KernelProfileLaw.identDistrib_of_common ν f hf P P g hg _ _
    ⟨L.measurable.aemeasurable,R.measurable.aemeasurable,L.map_eq.trans R.map_eq.symm⟩ G hG hfG hgG

end BCCK.IsonormalProfileLaw
