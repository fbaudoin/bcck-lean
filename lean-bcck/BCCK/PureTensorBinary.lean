module
public import PAM.OrderedWienerPure
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # The actual completed tensor power expands over binary slot choices -/

@[expose] public section
open Finset UniformSpace
open scoped TensorProduct BigOperators
noncomputable section
namespace BCCK.PureTensorBinary
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Expanding the genuine pure power of a scaled sum records one factor per selected slot. -/
theorem pure_add (n : ℕ) (a : ℝ) (u v : H) :
    pureHilbert H (fun _ : Fin n ↦ a • u+v) =
      ∑ S : Finset (Fin n), a^S.card •
        pureHilbert H (S.piecewise (fun _ ↦ u) (fun _ ↦ v)) := by
  have h := (pureMultilinear H n).map_add_univ (fun _ ↦ a • u) (fun _ ↦ v)
  have hh := congrArg (fun w : Power H n ↦ (w : HilbertPower H n)) h
  change pureHilbert H (fun _ : Fin n ↦ a • u+v) =
      ((∑ S : Finset (Fin n), pure H (S.piecewise (fun _ ↦ a • u) (fun _ ↦ v)) : Power H n)
        : HilbertPower H n) at hh
  rw [hh]
  refine (map_sum (Completion.toComplₗᵢ : Power H n →ₗᵢ[ℝ] HilbertPower H n) _ _).trans ?_
  apply Finset.sum_congr rfl
  intro S _
  let r : Fin n → ℝ := fun i ↦ if i ∈ S then a else 1
  let w : Fin n → H := S.piecewise (fun _ ↦ u) (fun _ ↦ v)
  have he : S.piecewise (fun _ ↦ a • u) (fun _ ↦ v) = fun i ↦ r i • w i := by
    funext i
    by_cases hi : i ∈ S <;> simp [r,w,Finset.piecewise,hi]
  rw [he]
  have hm := (pureMultilinear H n).map_smul_univ r w
  change pure H (fun i ↦ r i • w i) = (∏ i, r i) • pure H w at hm
  change (↑(pure H (fun i ↦ r i • w i)) : HilbertPower H n) = _
  rw [hm, Completion.coe_smul]
  have hr : ∏ i, r i = a ^ S.card := by simp [r]
  rw [hr]
  rfl

end BCCK.PureTensorBinary
