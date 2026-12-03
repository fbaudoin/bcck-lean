module
public import PAM.OrderedWienerPure
public import PAM.TensorCompletion

/-! # Canonical concatenation of the actual finite tensor powers -/

@[expose] public section
open UniformSpace
open scoped TensorProduct
noncomputable section
namespace BCCK.TensorPowerAppend
open PAM.OrderedWienerTensor

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equality of degrees transports the actual tensor norm. -/
def castPower {n m : ℕ} (h : n = m) : Power H n ≃ₗᵢ[ℝ] Power H m :=
  h ▸ LinearIsometryEquiv.refl ℝ (Power H n)

theorem cast_pure {n m : ℕ} (h : n = m) (w : Fin n → H) :
    castPower H h (pure H w) = pure H (w ∘ Fin.cast h.symm) := by
  cases h
  rfl

/-- The actual degree-zero tensor is the scalar Hilbert space. -/
def scalar : Power H 0 ≃ₗᵢ[ℝ] ℝ :=
  { toLinearEquiv := ULift.moduleEquiv
    norm_map' := fun _ ↦ rfl }

/-- Reassociate the actual algebraic factors in the prescribed order. -/
def algebraic (m : ℕ) : (n : ℕ) → (Power H n ⊗[ℝ] Power H m) ≃ₗᵢ[ℝ] Power H (n+m)
  | 0 => ((TensorProduct.congrIsometry (scalar H) (LinearIsometryEquiv.refl ℝ _)).trans
      (TensorProduct.lidIsometry ℝ (Power H m))).trans (castPower H (Nat.zero_add m).symm)
  | n+1 => ((TensorProduct.assocIsometry ℝ H (Power H n) (Power H m)).trans
      ((algebraic m n).lTensor H)).trans (castPower H (Nat.add_right_comm n 1 m).symm)

/-- The algebraic isometry sends every pair of pure tensors to literal finite concatenation. -/
theorem algebraic_tmul (n m : ℕ) (u : Fin n → H) (v : Fin m → H) :
    algebraic H m n (pure H u ⊗ₜ[ℝ] pure H v) = pure H (Fin.append u v) := by
  induction n with
  | zero =>
    have he : algebraic H m 0 (pure H u ⊗ₜ[ℝ] pure H v) =
        castPower H (Nat.zero_add m).symm (pure H v) := by
      simp only [algebraic, LinearIsometryEquiv.trans_apply, TensorProduct.congrIsometry_apply,
        TensorProduct.congr_tmul, TensorProduct.lidIsometry_apply, TensorProduct.lid_tmul]
      change castPower H (Nat.zero_add m).symm ((1 : ℝ) • pure H v) = _
      rw [one_smul]
    rw [he, cast_pure, Fin.append_left_nil u v rfl]
  | succ n ih =>
    let w := fun i : Fin n ↦ u i.succ
    have he : u = Fin.cons (u 0) w := by funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    have hpack : Fin.append u v =
        Fin.cons (u 0) (Fin.append w v) ∘ Fin.cast (Nat.add_right_comm n 1 m) :=
      (congrArg (fun f ↦ Fin.append f v) he).trans (Fin.append_cons _ _ _)
    have hOuter := cast_pure H (Nat.add_right_comm n 1 m).symm (Fin.cons (u 0) (Fin.append w v))
    have hInner : algebraic H m (n+1) (pure H u ⊗ₜ[ℝ] pure H v) =
        castPower H (Nat.add_right_comm n 1 m).symm
          (u 0 ⊗ₜ[ℝ] algebraic H m n (pure H w ⊗ₜ[ℝ] pure H v)) := by
      have hp : pure H u = u 0 ⊗ₜ[ℝ] pure H w := rfl
      simp only [algebraic, hp, LinearIsometryEquiv.lTensor_def]
      rfl
    rw [hInner,ih]
    have hc : (u 0 ⊗ₜ[ℝ] pure H (Fin.append w v) : Power H (n+m+1)) =
        pure H (Fin.cons (u 0) (Fin.append w v)) := rfl
    rw [hc,hOuter,hpack]

end BCCK.TensorPowerAppend
