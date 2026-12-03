module
public import BCCK.JointL2Sections
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.IdentDistrib

/-! # Laws of actual jointly measurable spatial fields modulo the original null sets -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace BCCK.KernelProfileLaw

variable {A : Type*} [MeasurableSpace A] (ν : Measure A) [SFinite ν]
/-- A finite measure with exactly the original null sets. -/
def finiteMeasure : Measure A := (exists_isFiniteMeasure_absolutelyContinuous ν).choose

instance : IsFiniteMeasure (finiteMeasure ν) :=
  (exists_isFiniteMeasure_absolutelyContinuous ν).choose_spec.1

theorem ae_finiteMeasure : ae (finiteMeasure ν) = ae ν :=
  (exists_isFiniteMeasure_absolutelyContinuous ν).choose_spec.2.2.ae_le.antisymm
    (exists_isFiniteMeasure_absolutelyContinuous ν).choose_spec.2.1.ae_le

variable {Ω : Type*} [MeasurableSpace Ω]
  (f : A × Ω → ℝ) (hf : Measurable f)

include hf in
theorem memLp_arctan (ω : Ω) :
    MemLp (fun a ↦ Real.arctan (f (a,ω))) 2 (finiteMeasure ν) :=
  memLp_of_bounded (ae_of_all _ (fun a ↦ mem_Icc_of_Ioo (Real.arctan_mem_Ioo (f (a,ω)))))
    (Real.continuous_arctan.measurable.comp (hf.comp measurable_prodMk_right)).aestronglyMeasurable 2

/-- Arctangent encodes the actual measurable profile injectively modulo the original null sets. -/
def profile (ω : Ω) : Lp ℝ 2 (finiteMeasure ν) :=
  JointL2Sections.field (finiteMeasure ν) (fun q : Ω × A ↦ Real.arctan (f (q.2,q.1)))
    (memLp_arctan ν f hf) ω

/-- The coding has exactly the original spatial almost-everywhere equality relation. -/
theorem profile_eq_iff {Ξ : Type*} [MeasurableSpace Ξ]
    (g : A × Ξ → ℝ) (hg : Measurable g) (ω : Ω) (ξ : Ξ) :
    profile ν f hf ω = profile ν g hg ξ ↔
      (fun a ↦ f (a,ω)) =ᵐ[ν] fun a ↦ g (a,ξ) := by
  have h₁ := (memLp_arctan ν f hf ω).coeFn_toLp
  have h₂ := (memLp_arctan ν g hg ξ).coeFn_toLp
  rw [← ae_finiteMeasure ν]
  constructor
  · intro h
    filter_upwards [h₁,h₂] with a ha hb
    exact Real.arctan_injective (ha.symm.trans
      ((congrArg (fun u : Lp ℝ 2 (finiteMeasure ν) ↦ u a) h).trans hb))
  · intro h
    apply Lp.ext
    filter_upwards [h₁,h₂,h] with a ha hb he
    exact ha.trans ((congrArg Real.arctan he).trans hb.symm)

variable [MeasurableSpace.CountablyGenerated A]

include hf in
/-- The exact profile code is a strongly measurable random variable in the spatial parameter. -/
theorem stronglyMeasurable_profile : StronglyMeasurable (profile ν f hf) :=
  JointL2Sections.stronglyMeasurable_section (finiteMeasure ν) _
    (Real.continuous_arctan.measurable.comp (hf.comp measurable_swap)) _

/-- A common jointly measurable representation yields equality of genuine Borel profile laws. -/
theorem identDistrib_of_common {Ξ W : Type*} [MeasurableSpace Ξ] [MeasurableSpace W]
    (P : Measure Ω) (Q : Measure Ξ) (g : A × Ξ → ℝ) (hg : Measurable g)
    (u : Ω → W) (v : Ξ → W) (h : IdentDistrib u v P Q)
    (G : A × W → ℝ) (hG : Measurable G)
    (hfu : ∀ᵐ ω ∂P, (fun a ↦ f (a,ω)) =ᵐ[ν] fun a ↦ G (a,u ω))
    (hgv : ∀ᵐ ξ ∂Q, (fun a ↦ g (a,ξ)) =ᵐ[ν] fun a ↦ G (a,v ξ)) :
    @IdentDistrib Ω Ξ (Lp ℝ 2 (finiteMeasure ν)) _ _ (borel _)
      (profile ν f hf) (profile ν g hg) P Q := by
  borelize (↥(Lp ℝ 2 (finiteMeasure ν)))
  have h₁ := IdentDistrib.of_ae_eq (stronglyMeasurable_profile ν f hf).measurable.aemeasurable
    (hfu.mono (fun ω hω ↦ (profile_eq_iff ν f hf G hG ω (u ω)).mpr hω))
  have h₂ := IdentDistrib.of_ae_eq (stronglyMeasurable_profile ν g hg).measurable.aemeasurable
    (hgv.mono (fun ξ hξ ↦ (profile_eq_iff ν g hg G hG ξ (v ξ)).mpr hξ))
  exact h₁.trans ((h.comp (stronglyMeasurable_profile ν G hG).measurable).trans h₂.symm)

end BCCK.KernelProfileLaw
