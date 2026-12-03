module

public import BCCK.ProductL2Tensor
public import BCCK.SobolevCompletion

/-! # Actual product of full-test covariance-null Hilbert completions

The algebraic tensor of the original full test modules carries its actual
product transform. Its transform-null quotient and completion are onto the
completed tensor of the two original Hilbert spaces, by actual test density.
General joint scalar tests require a separate covariance approximation theorem.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace BCCK.ProductCovarianceTensor
variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (ν : Measure X) (μ : Measure Y) [SigmaFinite ν] [SigmaFinite μ]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (J : E →ₗ[ℝ] Lp ℝ 2 ν) (L : F →ₗ[ℝ] Lp ℝ 2 μ)
local notation "HE" => SobolevCompletion.Hilbert J
local notation "HF" => SobolevCompletion.Hilbert L

local instance tensorBoundedSMul : IsBoundedSMul ℝ (HE ⊗[ℝ] HF) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := HE ⊗[ℝ] HF)

local instance completedTensorNormedSpace : NormedSpace ℝ (Completion (HE ⊗[ℝ] HF)) :=
  Completion.instNormedSpace ℝ (HE ⊗[ℝ] HF)

local instance testTensorGroup : AddCommGroup (E ⊗[ℝ] F) :=
  TensorProduct.addCommGroup (R := ℝ) (M := E) (N := F)

/-- Literal finite products of original full tests in the completed original Hilbert tensor. -/
def rawTensor : (E ⊗[ℝ] F) →ₗ[ℝ] Completion (HE ⊗[ℝ] HF) :=
  (Completion.toComplₗᵢ : HE ⊗[ℝ] HF →ₗᵢ[ℝ] Completion (HE ⊗[ℝ] HF)).toLinearMap.comp
    (TensorProduct.map (SobolevCompletion.embed J) (SobolevCompletion.embed L))

/-- Actual factorwise J maps into the original scalar product-L², without onto assumptions on J. -/
def physical : Completion (HE ⊗[ℝ] HF) →ₗᵢ[ℝ] Lp ℝ 2 (ν.prod μ) :=
  (ProductL2Tensor.equivalence ν μ).toLinearIsometry.comp
    (PAM.CompletedTensorMap.map (SobolevCompletion.realization J) (SobolevCompletion.realization L))

/-- The actual original physical product transform, defining the product null relation. -/
def transform : (E ⊗[ℝ] F) →ₗ[ℝ] Lp ℝ 2 (ν.prod μ) :=
  (physical ν μ J L).toLinearMap.comp (rawTensor ν μ J L)

/-- Every elementary product uses the original two transforms on the original measures. -/
theorem transform_tmul (f : E) (g : F) :
    transform ν μ J L (f ⊗ₜ[ℝ] g) = PAM.L2Fubini.row ν μ (L g) (J f) := by
  change ProductL2Tensor.equivalence ν μ
    (PAM.CompletedTensorMap.map (SobolevCompletion.realization J) (SobolevCompletion.realization L)
      ((SobolevCompletion.embed J f ⊗ₜ[ℝ] SobolevCompletion.embed L g : HE ⊗[ℝ] HF) :
        Completion (HE ⊗[ℝ] HF))) = _
  rw [PAM.CompletedTensorMap.map_tmul, SobolevCompletion.realization_embed,
    SobolevCompletion.realization_embed, ProductL2Tensor.equivalence_tmul]

/-- Literal original product-transform representative for every pair of full tests. -/
theorem transform_tmul_ae (f : E) (g : F) :
    transform ν μ J L (f ⊗ₜ[ℝ] g) =ᵐ[ν.prod μ] (fun q ↦ J f q.1 * L g q.2) := by
  rw [transform_tmul]
  exact PAM.L2Fubini.row_ae_eq ν μ (L g) (J f)

/-- The full algebraic-product transform-null quotient and its actual Hilbert completion. -/
abbrev Hilbert := SobolevCompletion.Hilbert (transform ν μ J L)

/-- Actual completion into the original completed tensor, preserving its original norm. -/
def tensor : Hilbert ν μ J L →ₗᵢ[ℝ] Completion (HE ⊗[ℝ] HF) :=
  PAM.IsometricCompletionTransport.completed (E := E ⊗[ℝ] F)
    (F := Lp ℝ 2 (ν.prod μ)) (H := Completion (HE ⊗[ℝ] HF)) (transform ν μ J L) (rawTensor ν μ J L)
    (fun f ↦ ((physical ν μ J L).norm_map (rawTensor ν μ J L f)).symm)

/-- Every original finite full-test tensor retains its literal original tensor class. -/
theorem tensor_embed (f : E ⊗[ℝ] F) :
    tensor ν μ J L (SobolevCompletion.embed (transform ν μ J L) f) = rawTensor ν μ J L f :=
  PAM.IsometricCompletionTransport.completed_mk (E := E ⊗[ℝ] F)
    (F := Lp ℝ 2 (ν.prod μ)) (H := Completion (HE ⊗[ℝ] HF)) _ _ _ f

/-- Actual full-test density in each factor proves onto-ness of the product null completion. -/
theorem surjective_tensor : Function.Surjective (tensor ν μ J L) := by
  let R := LinearMap.range (tensor ν μ J L).toLinearMap
  have hR : IsClosed (R : Set (Completion (HE ⊗[ℝ] HF))) :=
    (tensor ν μ J L).isometry.isUniformInducing.isComplete_range.isClosed
  have hpure (a : HE) (b : HF) : ((a ⊗ₜ[ℝ] b : HE ⊗[ℝ] HF) : Completion (HE ⊗[ℝ] HF)) ∈ R := by
    refine (SobolevCompletion.denseRange_embed J).induction_on a ?_ ?_
    · exact hR.preimage ((Completion.continuous_coe _).comp
        (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const)))
    · intro f
      refine (SobolevCompletion.denseRange_embed L).induction_on b ?_ ?_
      · exact hR.preimage ((Completion.continuous_coe _).comp
          (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id)))
      · intro g
        exact ⟨SobolevCompletion.embed (transform ν μ J L) (f ⊗ₜ[ℝ] g), tensor_embed ν μ J L _⟩
  intro h
  change h ∈ R
  refine Completion.induction_on h hR ?_
  intro h
  induction h using TensorProduct.inductionOn with
  | tmul a b => exact hpure a b
  | add a b ha hb =>
    rw [Completion.coe_add]
    exact R.add_mem ha hb

/-- Genuine onto product-covariance completion/tensor equivalence, with no density premise supplied. -/
def equivalence : Hilbert ν μ J L ≃ₗᵢ[ℝ] Completion (HE ⊗[ℝ] HF) :=
  LinearIsometryEquiv.ofSurjective (tensor ν μ J L) (surjective_tensor ν μ J L)

/-- The true physical realization commutes with the actual full-test product completion. -/
theorem realization_tensor (f : Hilbert ν μ J L) :
    physical ν μ J L (tensor ν μ J L f) = SobolevCompletion.realization (transform ν μ J L) f := by
  refine Completion.induction_on f
    (isClosed_eq ((physical ν μ J L).continuous.comp (tensor ν μ J L).continuous)
      (SobolevCompletion.realization (transform ν μ J L)).continuous) ?_
  intro q
  obtain ⟨g, rfl⟩ := SeparationQuotient.surjective_mk q
  change physical ν μ J L (tensor ν μ J L (SobolevCompletion.embed (transform ν μ J L) g)) = _
  erw [tensor_embed, SobolevCompletion.realization_embed]
  rfl
end BCCK.ProductCovarianceTensor
