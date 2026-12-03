module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real Hilbert tensors and vector-valued L²

A deterministic Hilbert tensor is realized as an actual vector-valued L²
function. Its isometry is proved on finite tensors before completion. This
bridge has no Wiener-integral or stochastic-isometry premise.
-/

@[expose] public section

open MeasureTheory UniformSpace
open scoped TensorProduct

noncomputable section

namespace PAM.TensorLp

variable {X S A : Type*} [MeasurableSpace X] (ν : Measure X)
  [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- The completed binary deterministic Hilbert tensor product. -/
abbrev Tensor := Completion (S ⊗[ℝ] A)

/-- Tensoring with one fixed vector, into the actual completed tensor norm. -/
def vector : A →L[ℝ] S →L[ℝ] Tensor (S := S) (A := A) :=
  ((TensorProduct.mk ℝ S A).flip.compr₂
    (Completion.toComplₗᵢ : S ⊗[ℝ] A →ₗᵢ[ℝ] Tensor (S := S) (A := A)).toLinearMap).mkContinuous₂
      1 (fun a s ↦ by simp [mul_comm])

/-- Pointwise tensoring of a genuine deterministic L² function. -/
def row : A →L[ℝ] Lp S 2 ν →L[ℝ] Lp (Tensor (S := S) (A := A)) 2 ν :=
  (vector (S := S) (A := A)).compLpL₂ 2 ν

/-- The pointwise representative of the actual L² tensor row. -/
theorem row_ae_eq (a : A) (h : Lp S 2 ν) :
    row ν a h =ᵐ[ν] (fun x ↦ ((h x ⊗ₜ[ℝ] a : S ⊗[ℝ] A) : Tensor (S := S) (A := A))) :=
  (vector a).coeFn_compLp h

/-- Tensor rows have the exact original product pairing. -/
theorem inner_row (a b : A) (h k : Lp S 2 ν) :
    inner ℝ (row ν a h) (row ν b k) = inner ℝ h k * inner ℝ a b := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, inner ℝ (h x) (k x) * inner ℝ a b ∂ν := by
      apply integral_congr_ae
      filter_upwards [row_ae_eq ν a h, row_ae_eq ν b k] with x hx hy
      rw [hx, hy, Completion.inner_coe, TensorProduct.inner_tmul]
    _ = _ := integral_mul_const _ _

/-- Actual finite-tensor realization, with no choice of scalar representatives. -/
def raw : (Lp S 2 ν ⊗[ℝ] A) →ₗ[ℝ] Lp (Tensor (S := S) (A := A)) 2 ν :=
  TensorProduct.lift (row ν).toLinearMap₁₂.flip

/-- A pure tensor realizes its literal pointwise tensor row. -/
theorem raw_tmul (h : Lp S 2 ν) (a : A) : raw ν (h ⊗ₜ[ℝ] a) = row ν a h := rfl

/-- Exact pairing of finite tensors, including all covariance-null cancellations. -/
theorem inner_raw (u v : Lp S 2 ν ⊗[ℝ] A) :
    inner ℝ (raw ν u) (raw ν v) = inner ℝ u v := by
  induction u using TensorProduct.inductionOn with
  | tmul h a =>
    induction v using TensorProduct.inductionOn with
    | tmul k b => exact inner_row ν a b h k
    | add v w hv hw => simp only [map_add, inner_add_right, hv, hw]
  | add u v hu hv => simp only [map_add, inner_add_left, hu, hv]

set_option maxHeartbeats 800000 in
/-- Finite tensors are isometric in the original deterministic Hilbert norm. -/
def rawIsometry : (Lp S 2 ν ⊗[ℝ] A) →ₗᵢ[ℝ] Lp (Tensor (S := S) (A := A)) 2 ν :=
  { toLinearMap := raw ν
    norm_map' := fun u ↦ by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_raw] }

/-- Realization on the completed deterministic tensor product. -/
def realize : Completion (Lp S 2 ν ⊗[ℝ] A) →ₗᵢ[ℝ]
    Lp (Tensor (S := S) (A := A)) 2 ν :=
  (rawIsometry ν).fromCompletion

/-- The completed realization preserves the literal pointwise pure-tensor representative. -/
theorem realize_tmul_ae_eq (h : Lp S 2 ν) (a : A) :
    realize ν ((h ⊗ₜ[ℝ] a : Lp S 2 ν ⊗[ℝ] A) : Completion (Lp S 2 ν ⊗[ℝ] A))
      =ᵐ[ν] (fun x ↦ ((h x ⊗ₜ[ℝ] a : S ⊗[ℝ] A) : Tensor (S := S) (A := A))) := by
  rw [realize, LinearIsometry.fromCompletion_apply_coe]
  exact row_ae_eq ν a h

end PAM.TensorLp
