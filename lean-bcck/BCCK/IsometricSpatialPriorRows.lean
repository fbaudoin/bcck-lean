module
public import BCCK.WhiteSpatialPriorRows
/-! # Actual spatial prior sections through a possibly nononto isometry

The original spatial factor is mapped by its genuine scalar L² isometry,
while the completed prior Hilbert factor is retained. Completion and pure
factor identities prove the full product diagram and its actual a.e. sections.
Surjectivity of the spatial realization is never assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct
noncomputable section
namespace BCCK.IsometricSpatialPriorRows
variable {X E K : Type*} [MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  (J : E →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- Genuine prior-valued spatial L² sections with the original spatial isometry. -/
def sections : Completion (E ⊗[ℝ] K) →ₗᵢ[ℝ] Lp K 2 μ :=
  (WhiteSpatialPriorRows.sections μ).toLinearIsometry.comp
    (PAM.CompletedTensorMap.map J LinearIsometry.id)

/-- Both actual pure factors retain their literal original representatives. -/
theorem sections_tmul (v : E) (h : K) :
    sections μ J ((v ⊗ₜ[ℝ] h : E ⊗[ℝ] K) : Completion (E ⊗[ℝ] K)) =
      PAM.ScalarTensorLp.row μ h (J v) := by
  change WhiteSpatialPriorRows.sections μ (PAM.CompletedTensorMap.map J
    LinearIsometry.id ((v ⊗ₜ[ℝ] h : E ⊗[ℝ] K) : Completion (E ⊗[ℝ] K))) = _
  rw [PAM.CompletedTensorMap.map_tmul]
  exact WhiteSpatialPriorRows.sections_tmul μ (J v) h

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
  (L : K →ₗᵢ[ℝ] Lp ℝ 2 ν)

/-- The actual completed product map commutes with genuine prior-valued sections. -/
theorem product_diagram (w : Completion (E ⊗[ℝ] K)) :
    ProductL2Tensor.equivalence μ ν (PAM.CompletedTensorMap.map J L w) =
      HilbertFieldRealization.product μ ν L (sections μ J w) := by
  refine Completion.induction_on w
    (isClosed_eq ((ProductL2Tensor.equivalence μ ν).continuous.comp
      (PAM.CompletedTensorMap.map J L).continuous)
      ((HilbertFieldRealization.product μ ν L).continuous.comp (sections μ J).continuous)) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v h =>
    rw [PAM.CompletedTensorMap.map_tmul, sections_tmul]
    have hh := WhiteSpatialPriorRows.product_tmul μ ν L (J v) h
    rw [WhiteSpatialPriorRows.sections_tmul] at hh
    exact (ProductL2Tensor.equivalence_tmul μ ν (J v) (L h)).trans hh.symm
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb

/-- The full completed scalar product retains the original prior-vector section a.e. -/
theorem factor_sections (w : Completion (E ⊗[ℝ] K)) :
    ∀ᵐ y ∂μ,
      (fun z ↦ ProductL2Tensor.equivalence μ ν
        (PAM.CompletedTensorMap.map J L w) (y,z)) =ᵐ[ν]
          (L (sections μ J w y) : Y → ℝ) := by
  have hs := NestedL2Sections.hilbert_sections μ ν L (sections μ J w)
  have he := product_diagram μ J ν L w
  filter_upwards [hs] with y hs
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun z ↦
    congrArg (fun f : Lp ℝ 2 (μ.prod ν) ↦ f (y,z)) he)) hs

end BCCK.IsometricSpatialPriorRows
