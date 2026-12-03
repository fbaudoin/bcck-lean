module
public import BCCK.IndependentLpSubspaces
public import BCCK.ProbabilityL2BochnerSections

/-! # Genuine original spatial integrals of independent L² section products -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.IndependentSectionProduct

variable {A Ω : Type*} [MeasurableSpace A] [m₀ : MeasurableSpace Ω]
  (ν : Measure A) (P : Measure Ω)
  (m₁ m₂ : MeasurableSpace Ω) (hi : Indep m₁ m₂ P)
local notation "U" => @lpMeas Ω ℝ ℝ _ _ _ m₁ m₀ 2 P
local notation "V" => @lpMeas Ω ℝ ℝ _ _ _ m₂ m₀ 2 P
local notation "L" => @Lp Ω ℝ m₀ _ 2 P
local notation "C" => @IndependentLpSubspaces.continuousBilinear Ω m₀ P m₁ m₂ hi

/-- Joint continuity makes the actual independent product a strongly measurable section curve. -/
theorem stronglyMeasurable_product
    (f : A → U) (g : A → V) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (show A → L from fun a ↦
      (@IndependentLpSubspaces.continuousBilinear Ω m₀ P m₁ m₂ hi) (f a) (g a)) := by
  let B : U →L[ℝ] V →L[ℝ] L := C
  exact B.continuous₂.comp_stronglyMeasurable (hf.prodMk hg)

/-- A genuine spatial bound for the product of the factor norms suffices for Bochner integration. -/
theorem integrable_product
    (f : A → U) (g : A → V) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (h : Integrable (fun a : A ↦ ‖f a‖*‖g a‖) ν) :
    Integrable (show A → L from fun a ↦
      (@IndependentLpSubspaces.product Ω m₀ P m₁ m₂ hi) (f a) (g a)) ν := by
  apply (integrable_norm_iff
    (@stronglyMeasurable_product A Ω _ m₀ P m₁ m₂ hi f g hf hg).aestronglyMeasurable).mp
  exact h.congr (Filter.Eventually.of_forall (fun a : A ↦
    (@IndependentLpSubspaces.norm_product Ω m₀ P m₁ m₂ hi (f a) (g a)).symm))

variable [SFinite ν] [IsProbabilityMeasure P]

/-- The actual Bochner average is the literal product section integral on original samples. -/
theorem integral_ae
    (f : A → U) (g : A → V) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (r s : A × Ω → ℝ) (hr : @Measurable _ _ ((inferInstance : MeasurableSpace A).prod m₀) _ r)
    (hs : @Measurable _ _ ((inferInstance : MeasurableSpace A).prod m₀) _ s)
    (h : Integrable (fun a : A ↦ ‖f a‖*‖g a‖) ν)
    (hrf : ∀ a, (fun ω ↦ r (a,ω)) =ᵐ[P] (f a).val)
    (hsg : ∀ a, (fun ω ↦ s (a,ω)) =ᵐ[P] (g a).val) :
    (∀ᵐ ω ∂P, Integrable (fun a : A ↦ r (a,ω)*s (a,ω)) ν) ∧
    ((∫ a, (show A → L from fun a ↦
      (@IndependentLpSubspaces.product Ω m₀ P m₁ m₂ hi) (f a) (g a)) a ∂ν : L) : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ ∫ a, r (a,ω)*s (a,ω) ∂ν) := by
  let : MeasurableSpace Ω := m₀
  let F := fun a : A ↦ (@IndependentLpSubspaces.product Ω m₀ P m₁ m₂ hi) (f a) (g a)
  let G := fun q ↦ r q * s q
  have hF : Integrable F ν := @integrable_product A Ω _ m₀ ν P m₁ m₂ hi f g hf hg h
  have hG : Measurable G := hr.mul hs
  have he (a : A) : (F a : Ω → ℝ) =ᵐ[P] fun ω ↦ G (a,ω) :=
    (@IndependentLpSubspaces.product_ae Ω m₀ P m₁ m₂ hi (f a) (g a)).trans
      ((hrf a).symm.mul (hsg a).symm)
  exact ⟨ProbabilityL2BochnerSections.sections_integrable ν P F G hF hG (ae_of_all ν he),
    ProbabilityL2BochnerSections.integral_ae ν P F G hF hG (ae_of_all ν he)⟩

end BCCK.IndependentSectionProduct
