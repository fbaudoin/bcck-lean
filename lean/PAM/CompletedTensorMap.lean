module

public import PAM.TensorCompletion

/-! # Actual completed tensor functor on real Hilbert isometries -/

@[expose] public section
open UniformSpace
open scoped TensorProduct
noncomputable section
namespace PAM.CompletedTensorMap

variable {E F A B : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Complete the actual product isometry without changing either tensor norm. -/
def map (J : E →ₗᵢ[ℝ] F) (K : A →ₗᵢ[ℝ] B) :
    Completion (E ⊗[ℝ] A) →ₗᵢ[ℝ] Completion (F ⊗[ℝ] B) :=
  (TensorProduct.mapIsometry J K).completion

/-- The completed product map retains every original finite pure tensor. -/
theorem map_tmul (J : E →ₗᵢ[ℝ] F) (K : A →ₗᵢ[ℝ] B) (e : E) (a : A) :
    map J K ((e ⊗ₜ[ℝ] a : E ⊗[ℝ] A) : Completion (E ⊗[ℝ] A)) =
      ((J e ⊗ₜ[ℝ] K a : F ⊗[ℝ] B) : Completion (F ⊗[ℝ] B)) := by
  rw [map, LinearIsometry.completion_apply_coe]
  rfl

end PAM.CompletedTensorMap
