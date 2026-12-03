module
public import BCCK.ClosedFormResolvent
public import Mathlib.Analysis.Normed.Ring.Units

/-! # Actual small-parameter resolvents of a nonnegative closed form -/

@[expose] public section
open Set
open scoped InnerProductSpace Ring
noncomputable section

namespace BCCK.ClosedFormYosidaResolvent

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : ∀ v, ‖j v‖ ≤ ‖v‖)

local notation "R" => ClosedFormResolvent.resolvent j
local notation "L" => (H →L[ℝ] H)

include hj in
theorem complement_norm_le : ‖1-R‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hRf := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hj (j.adjoint f))
  change ‖j (j.adjoint f)‖^2 ≤ ‖j.adjoint f‖^2 at hRf
  have hadj : inner ℝ f (j (j.adjoint f)) = ‖j.adjoint f‖^2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
  have hadj' : inner ℝ (j (j.adjoint f)) f = ‖j.adjoint f‖^2 := by
    rw [← hadj,real_inner_comm]
  have hdiag : ‖f-j (j.adjoint f)‖^2 = ‖f‖^2 - 2*‖j.adjoint f‖^2 + ‖j (j.adjoint f)‖^2 := by
    rw [← real_inner_self_eq_norm_sq (f-j (j.adjoint f))]
    simp only [inner_sub_left,inner_sub_right,hadj,hadj',real_inner_self_eq_norm_sq]
    ring
  change ‖f-j (j.adjoint f)‖^2 ≤ ‖f‖^2
  rw [hdiag]
  linarith [sq_nonneg ‖j.adjoint f‖]

/-- The small-parameter equation reduces to the inverse of a strict bounded perturbation. -/
def coefficient (δ : ℝ) : L := 1 - (1-δ) • (1-R)

theorem coefficient_eq (δ : ℝ) : coefficient j δ = δ • (1:L) + (1-δ) • R := by
  unfold coefficient
  module

include hj in
theorem coefficient_unit (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsUnit (coefficient j δ) := by
  have hn : ‖(1-δ) • (1-R)‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hδ₁)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hδ₁) (complement_norm_le j hj)).trans_lt (by linarith)
  exact ⟨Units.oneSub _ hn,rfl⟩

/-- The actual `(I - δ A)⁻¹` with its bounded operator value. -/
def small (δ : ℝ) : L := Ring.inverse (coefficient j δ) * R

include hj in
theorem coefficient_mul_small (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    coefficient j δ * small j δ = R := by
  rw [small,← mul_assoc,Ring.mul_inverse_cancel _ (coefficient_unit j hj δ hδ hδ₁),one_mul]

include hj in
theorem small_weakGraph (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : H) :
    ClosedFormAssociation.WeakGraph j (small j δ f) (δ⁻¹ • (small j δ f-f)) := by
  let u := small j δ f
  have he := DFunLike.congr_fun (coefficient_mul_small j hj δ hδ hδ₁) f
  change coefficient j δ u = R f at he
  rw [coefficient_eq] at he
  change δ • u + (1-δ) • R u = R f at he
  rw [ClosedFormAssociation.weakGraph_iff]
  change R (u - δ⁻¹ • (u-f)) = u
  apply (smul_right_injective H hδ.ne')
  change δ • R (u - δ⁻¹ • (u-f)) = δ • u
  rw [← map_smul,smul_sub,smul_smul,mul_inv_cancel₀ hδ.ne',one_smul,
    map_sub,map_smul,map_sub]
  calc
    δ • R u - (R u - R f) = R f - (1-δ) • R u := by module
    _ = δ • u := (eq_sub_of_add_eq he).symm

include hj in
theorem small_norm_apply_le (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f : H) :
    ‖small j δ f‖ ≤ ‖f‖ := by
  let u := small j δ f
  obtain ⟨v,hv,he⟩ := small_weakGraph j hj δ hδ hδ₁ f
  have hd := he v
  change ClosedFormAssociation.energy j v v = -inner ℝ (δ⁻¹ • (u-f)) (j v) at hd
  change j v = u at hv
  rw [hv,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq] at hd
  have hE := ClosedFormAssociation.energy_nonneg j hj v
  have h := real_inner_le_norm f u
  have hn : ‖u‖^2 - inner ℝ f u ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (inv_pos.mpr hδ)
    rw [← neg_nonneg, ← hd]
    exact hE
  change ‖u‖ ≤ ‖f‖
  by_contra! hn'
  have hp : 0 < ‖u‖ := (norm_nonneg f).trans_lt hn'
  have hs := mul_lt_mul_of_pos_right hn' hp
  nlinarith

end BCCK.ClosedFormYosidaResolvent
