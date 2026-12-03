module

public import BCCK.NestedL2Sections
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Exact joint-field range of a complete covariance-Hilbert realization

Actual section classes characterize the temporal realization's range.
The spatial adjoint supplies a bounded recovery map, without point evaluation.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.HilbertFieldRange
variable {T X H : Type*} [MeasurableSpace T] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ν : Measure T) (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- The genuine spatial Hilbert adjoint of the actual realization. -/
def reverse : Lp ℝ 2 μ →L[ℝ] H := J.toContinuousLinearMap.adjoint

omit [SigmaFinite μ] in
/-- The actual adjoint recovers every original covariance-Hilbert vector exactly. -/
theorem reverse_apply (u : H) : reverse μ J (J u) = u := by
  apply ext_inner_left ℝ
  intro v
  rw [reverse, J.toContinuousLinearMap.adjoint_inner_right]
  exact J.inner_map_map v u

/-- Actual bounded temporal recovery from all original scalar product-L² fields. -/
def recover : Lp ℝ 2 (ν.prod μ) →L[ℝ] Lp H 2 ν :=
  ((reverse μ J).compLpL 2 ν).comp
    (NestedL2Equivalence.equivalence ν μ).symm.toLinearIsometry.toContinuousLinearMap

/-- Product-space fields whose actual spatial sections lie in the covariance-Hilbert image
are exactly the temporal realization's genuine range. -/
theorem mem_range_iff (F : Lp ℝ 2 (ν.prod μ)) :
    F ∈ Set.range (HilbertFieldRealization.product ν μ J) ↔
      ∀ᵐ t ∂ν, ∃ u : H, (fun x ↦ F (t, x)) =ᵐ[μ] (J u : X → ℝ) := by
  constructor
  · rintro ⟨g, rfl⟩
    filter_upwards [NestedL2Sections.hilbert_sections ν μ J g] with t ht
    exact ⟨g t, ht⟩
  · intro hF
    let f := (NestedL2Equivalence.equivalence ν μ).symm F
    have hs := NestedL2Sections.inverse_sections ν μ F
    have hr := (reverse μ J).coeFn_compLpL f
    have hj := HilbertFieldRealization.nestedLinear_ae ν μ J (recover ν μ J F)
    have he : HilbertFieldRealization.nested ν μ J (recover ν μ J F) = f := by
      apply Lp.ext
      filter_upwards [hs, hF, hr, hj] with t hst hFt hrt hjt
      obtain ⟨u, hu⟩ := hFt
      have hfu : f t = J u := Lp.ext (hst.symm.trans hu)
      change (recover ν μ J F) t = reverse μ J (f t) at hrt
      change (HilbertFieldRealization.nested ν μ J (recover ν μ J F)) t = _ at hjt
      rw [hjt, hrt, hfu, reverse_apply]
    refine ⟨recover ν μ J F, ?_⟩
    change NestedL2Equivalence.equivalence ν μ
      (HilbertFieldRealization.nested ν μ J (recover ν μ J F)) = F
    rw [he]
    exact (NestedL2Equivalence.equivalence ν μ).apply_symm_apply F

/-- The actual recovery map is an inverse on every original realized temporal field. -/
theorem recover_product (f : Lp H 2 ν) :
    recover ν μ J (HilbertFieldRealization.product ν μ J f) = f := by
  apply Lp.ext
  have he : (NestedL2Equivalence.equivalence ν μ).symm
      (HilbertFieldRealization.product ν μ J f) = HilbertFieldRealization.nested ν μ J f :=
    (NestedL2Equivalence.equivalence ν μ).symm_apply_apply _
  have hr := (reverse μ J).coeFn_compLpL
    ((NestedL2Equivalence.equivalence ν μ).symm (HilbertFieldRealization.product ν μ J f))
  filter_upwards [hr, HilbertFieldRealization.nestedLinear_ae ν μ J f] with t hrt hjt
  change recover ν μ J (HilbertFieldRealization.product ν μ J f) t = _ at hrt
  change (HilbertFieldRealization.nested ν μ J f) t = J (f t) at hjt
  rw [hrt, he]
  change reverse μ J (HilbertFieldRealization.nested ν μ J f t) = f t
  rw [hjt, reverse_apply]

/-- Actual recovery followed by actual realization fixes every joint field with realizable sections. -/
theorem product_recover (F : Lp ℝ 2 (ν.prod μ))
    (hF : ∀ᵐ t ∂ν, ∃ u : H, (fun x ↦ F (t, x)) =ᵐ[μ] (J u : X → ℝ)) :
    HilbertFieldRealization.product ν μ J (recover ν μ J F) = F := by
  obtain ⟨g, rfl⟩ := (mem_range_iff ν μ J F).mpr hF
  rw [recover_product]

/-- Every genuinely square-integrable joint representative with realizable spatial sections
comes from an actual temporal covariance-Hilbert field, without choosing measurable point witnesses. -/
theorem exists_of_raw_sections (F : T × X → ℝ) (hF : MemLp F 2 (ν.prod μ))
    (hsections : ∀ᵐ t ∂ν, ∃ u : H, (fun x ↦ F (t, x)) =ᵐ[μ] (J u : X → ℝ)) :
    ∃ g : Lp H 2 ν, (HilbertFieldRealization.product ν μ J g : T × X → ℝ) =ᵐ[ν.prod μ] F := by
  have he := Measure.ae_ae_eq_curry_of_prod hF.coeFn_toLp
  have hs : ∀ᵐ t ∂ν, ∃ u : H,
      (fun x ↦ hF.toLp F (t, x)) =ᵐ[μ] (J u : X → ℝ) := by
    filter_upwards [he, hsections] with t het hst
    obtain ⟨u, hu⟩ := hst
    exact ⟨u, het.trans hu⟩
  refine ⟨recover ν μ J (hF.toLp F), ?_⟩
  rw [product_recover ν μ J (hF.toLp F) hs]
  exact hF.coeFn_toLp

end BCCK.HilbertFieldRange
