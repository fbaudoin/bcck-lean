module
public import BCCK.TensorPowerAppend

/-! # Exact continuous concatenation of the original completed Hilbert powers -/

@[expose] public section
open UniformSpace Set
open scoped TensorProduct
noncomputable section
namespace BCCK.CompletedTensorAppend
open PAM.OrderedWienerTensor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Scalar-preserving normed equivalences extend onto the genuine completions. -/
def extend (e : E ≃ₗᵢ[ℝ] F) : Completion E ≃ₗᵢ[ℝ] Completion F :=
  LinearIsometryEquiv.ofSurjective e.toLinearIsometry.completion (by
    intro y
    let L := e.toLinearIsometry.completion
    change y ∈ range L
    refine Completion.induction_on y L.isometry.isUniformInducing.isComplete_range.isClosed ?_
    intro f
    refine ⟨(e.symm f : E),?_⟩
    change e.toLinearIsometry.completion (e.symm f : E) = (f : Completion F)
    rw [LinearIsometry.completion_apply_coe]
    exact congrArg (fun v : F ↦ (v : Completion F)) (e.apply_symm_apply f))

theorem extend_coe (e : E ≃ₗᵢ[ℝ] F) (x : E) : extend e x = (e x : Completion F) :=
  LinearIsometry.completion_apply_coe e.toLinearIsometry x

/-- Eager completion of both actual factors is an onto isometry. -/
def both : Completion (E ⊗[ℝ] F) ≃ₗᵢ[ℝ] Completion (Completion E ⊗[ℝ] Completion F) :=
  (((PAM.TensorCompletion.right (E := E) (F := F)).trans
    (extend (TensorProduct.commIsometry ℝ E (Completion F)))).trans
    (PAM.TensorCompletion.right (E := Completion F) (F := E))).trans
    (extend (TensorProduct.commIsometry ℝ (Completion F) (Completion E)))

theorem right_tmul (e : E) (f : F) : PAM.TensorCompletion.right (E := E) (F := F)
      (↑(e ⊗ₜ[ℝ] f) : Completion (E ⊗[ℝ] F)) =
      (↑(e ⊗ₜ[ℝ] (f : Completion F)) : Completion (E ⊗[ℝ] Completion F)) :=
  PAM.TensorCompletion.rightMap_tmul e f

theorem both_tmul (e : E) (f : F) :
    both (E := E) (F := F) (↑(e ⊗ₜ[ℝ] f) : Completion (E ⊗[ℝ] F)) =
      (↑((e : Completion E) ⊗ₜ[ℝ] (f : Completion F)) : Completion (Completion E ⊗[ℝ] Completion F)) := by
  simp only [both,LinearIsometryEquiv.trans_apply,right_tmul,
    extend_coe,TensorProduct.commIsometry_apply,TensorProduct.comm_tmul]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual completed ordered append is the isometric continuation of algebraic append. -/
def equivalence (n m : ℕ) :
    Completion (HilbertPower H n ⊗[ℝ] HilbertPower H m) ≃ₗᵢ[ℝ] HilbertPower H (n+m) :=
  (both (E := Power H n) (F := Power H m)).symm.trans (extend (TensorPowerAppend.algebraic H m n))

/-- The actual concatenation of two completed tensors. -/
def append (n m : ℕ) (u : HilbertPower H n) (v : HilbertPower H m) : HilbertPower H (n+m) :=
  equivalence H n m (↑(u ⊗ₜ[ℝ] v) : Completion (HilbertPower H n ⊗[ℝ] HilbertPower H m))

theorem append_pure (n m : ℕ) (u : Fin n → H) (v : Fin m → H) :
    append H n m (pureHilbert H u) (pureHilbert H v) = pureHilbert H (Fin.append u v) := by
  have h := both_tmul (PAM.OrderedWienerTensor.pure H u) (PAM.OrderedWienerTensor.pure H v)
  unfold append equivalence
  rw [LinearIsometryEquiv.trans_apply]
  change extend (TensorPowerAppend.algebraic H m n)
    ((both (E := Power H n) (F := Power H m)).symm
      (↑((PAM.OrderedWienerTensor.pure H u : HilbertPower H n) ⊗ₜ[ℝ]
        (PAM.OrderedWienerTensor.pure H v : HilbertPower H m)))) = _
  rw [← h,LinearIsometryEquiv.symm_apply_apply,extend_coe,TensorPowerAppend.algebraic_tmul]
  rfl

theorem norm_append (n m : ℕ) (u : HilbertPower H n) (v : HilbertPower H m) :
    ‖append H n m u v‖ = ‖u‖ * ‖v‖ := by
  unfold append
  rw [LinearIsometryEquiv.norm_map,Completion.norm_coe,TensorProduct.norm_tmul]

/-- The genuine bilinear completed append is jointly continuous in its two tensor factors. -/
theorem continuous_append (n m : ℕ) :
    Continuous (fun q : HilbertPower H n × HilbertPower H m ↦ append H n m q.1 q.2) :=
  (equivalence H n m).continuous.comp ((Completion.continuous_coe _).comp TensorProduct.continuous_tmul)

/-- The actual concatenation has the same bounded bilinear structure at every degree. -/
def bilinear (n m : ℕ) : HilbertPower H n →L[ℝ] HilbertPower H m →L[ℝ] HilbertPower H (n+m) :=
  (LinearMap.mk₂ ℝ (append H n m)
    (by intro u w v; simp only [append,TensorProduct.add_tmul,Completion.coe_add,map_add])
    (by
      intro a u v
      rw [append,append,← TensorProduct.smul_tmul',Completion.coe_smul,map_smul])
    (by intro u v w; simp only [append,TensorProduct.tmul_add,Completion.coe_add,map_add])
    (by intro a u v; simp only [append,TensorProduct.tmul_smul,Completion.coe_smul,map_smul])).mkContinuous₂
    1 (fun u v ↦ by
      change ‖append H n m u v‖ ≤ 1 * ‖u‖ * ‖v‖
      rw [norm_append,one_mul])

theorem bilinear_apply (n m : ℕ) (u : HilbertPower H n) (v : HilbertPower H m) :
    bilinear H n m u v = append H n m u v := rfl

end BCCK.CompletedTensorAppend
