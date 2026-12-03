module

public import PAM.TensorLp

/-!
# Completion in one Hilbert tensor factor

Completing the right factor does not change the completed tensor product.
Finite pure tensors determine the actual isometry and its dense image. The
auxiliary L² map transports any proved linear isometry pointwise.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct

noncomputable section

namespace PAM.TensorCompletion

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The actual right-factor completion map in the original tensor norm. -/
def rightMap : Completion (E ⊗[ℝ] F) →ₗᵢ[ℝ] Completion (E ⊗[ℝ] Completion F) :=
  (TensorProduct.mapIsometry (LinearIsometry.id : E →ₗᵢ[ℝ] E)
    (Completion.toComplₗᵢ : F →ₗᵢ[ℝ] Completion F)).completion

/-- Completing a factor preserves every finite literal pure tensor. -/
theorem rightMap_tmul (e : E) (f : F) :
    rightMap (((e ⊗ₜ[ℝ] f : E ⊗[ℝ] F)) : Completion (E ⊗[ℝ] F)) =
      (((e ⊗ₜ[ℝ] (f : Completion F) : E ⊗[ℝ] Completion F)) :
        Completion (E ⊗[ℝ] Completion F)) := by
  rw [rightMap, LinearIsometry.completion_apply_coe]
  rfl

/-- Completing one tensor factor has closed image. -/
theorem isClosed_range_rightMap : IsClosed (Set.range (rightMap (E := E) (F := F))) :=
  rightMap.isometry.isUniformInducing.isComplete_range.isClosed

/-- Every pure tensor with a completed right factor belongs to that image. -/
theorem tmul_mem_range_rightMap (e : E) (f : Completion F) :
    (((e ⊗ₜ[ℝ] f : E ⊗[ℝ] Completion F)) : Completion (E ⊗[ℝ] Completion F)) ∈
      LinearMap.range (rightMap (E := E) (F := F)).toLinearMap := by
  let R := LinearMap.range (rightMap (E := E) (F := F)).toLinearMap
  have hc : Continuous (fun f : Completion F ↦
      (((e ⊗ₜ[ℝ] f : E ⊗[ℝ] Completion F)) : Completion (E ⊗[ℝ] Completion F))) :=
    (Completion.continuous_coe _).comp
      (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id))
  refine Completion.induction_on f (isClosed_range_rightMap.preimage hc) ?_
  intro b
  exact ⟨((e ⊗ₜ[ℝ] b : E ⊗[ℝ] F) : Completion (E ⊗[ℝ] F)), rightMap_tmul e b⟩

/-- Dense finite tensors prove onto-ness; no completion-density premise is supplied. -/
theorem surjective_rightMap : Function.Surjective (rightMap (E := E) (F := F)) := by
  let R := LinearMap.range (rightMap (E := E) (F := F)).toLinearMap
  intro t
  change t ∈ R
  refine Completion.induction_on t isClosed_range_rightMap ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul e f => exact tmul_mem_range_rightMap e f
  | add a b ha hb =>
    rw [Completion.coe_add]
    exact R.add_mem ha hb

/-- Canonical isometric equivalence for completing a single tensor factor. -/
def right : Completion (E ⊗[ℝ] F) ≃ₗᵢ[ℝ] Completion (E ⊗[ℝ] Completion F) :=
  LinearIsometryEquiv.ofSurjective rightMap surjective_rightMap

/-- The inverse equivalence retains the original finite pure tensor. -/
theorem right_symm_tmul_coe (e : E) (f : F) :
    right.symm ((((e ⊗ₜ[ℝ] (f : Completion F) : E ⊗[ℝ] Completion F))) :
        Completion (E ⊗[ℝ] Completion F)) =
      (((e ⊗ₜ[ℝ] f : E ⊗[ℝ] F)) : Completion (E ⊗[ℝ] F)) := by
  apply (right (E := E) (F := F)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (rightMap_tmul e f).symm

section Lp

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

/-- A proved Hilbert linear isometry acts isometrically on actual vector-valued L². -/
def mapLp (L : E →ₗᵢ[ℝ] F) : Lp E 2 ν →ₗᵢ[ℝ] Lp F 2 ν where
  toLinearMap := L.toContinuousLinearMap.compLpₗ 2 ν
  norm_map' h := by
    change ‖L.toContinuousLinearMap.compLp h‖ = ‖h‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable h)
    filter_upwards [L.toContinuousLinearMap.coeFn_compLp h] with x hx
    rw [hx]
    exact L.norm_map (h x)

/-- The L² isometry acts by the literal value map on representatives. -/
theorem mapLp_ae_eq (L : E →ₗᵢ[ℝ] F) (h : Lp E 2 ν) :
    mapLp ν L h =ᵐ[ν] (fun x ↦ L (h x)) :=
  L.toContinuousLinearMap.coeFn_compLp h

end Lp

end PAM.TensorCompletion
