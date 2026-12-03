module
public import BCCK.ClosedFormYosidaResolvent

/-! # Variational estimates for the actual resolvent applied to a form vector -/

@[expose] public section
noncomputable section

namespace BCCK.AssociatedResolventVariation

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : ∀ v, ‖j v‖ ≤ ‖v‖)

local notation "E" => ClosedFormAssociation.energy j
local notation "Q" => ClosedFormYosidaResolvent.small j

omit [CompleteSpace V] [CompleteSpace H] in
theorem diagonal_sub (u v : V) : E (u-v) (u-v) = E u u - 2 * E u v + E v v := by
  simp only [ClosedFormAssociation.energy,inner_sub_left,inner_sub_right,map_sub,
    real_inner_comm v u,real_inner_comm (j v) (j u)]
  ring

omit [CompleteSpace V] [CompleteSpace H] in
theorem diagonal_add (u v : V) : E (u+v) (u+v) = E u u + 2 * E u v + E v v := by
  simp only [ClosedFormAssociation.energy,inner_add_left,inner_add_right,map_add,
    real_inner_comm v u,real_inner_comm (j v) (j u)]
  ring

include hj in
/-- Actual shifted resolvent representatives contract the energy and their
difference from the given form vector has a quantitative ambient bound. -/
theorem resolvent_error (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (u : V) :
    ∃ v : V, (j v = Q δ (j u)) ∧
      E v v ≤ E u u ∧
      ‖j v-j u‖^2 ≤ δ * E u u / 2 ∧
      E (v-u) (v-u) ≤ 4 * E u u := by
  obtain ⟨v,hv,hweak⟩ := ClosedFormYosidaResolvent.small_weakGraph j hj δ hδ hδ₁ (j u)
  have he := hweak (v-u)
  rw [← hv, map_sub, real_inner_smul_left, real_inner_self_eq_norm_sq] at he
  have hvsub : E v (v-u) = E v v - E v u := by
    simp only [ClosedFormAssociation.energy,inner_sub_right,map_sub]
    ring
  rw [hvsub] at he
  have hd := congrArg (δ*·) he
  change δ*(E v v-E v u) = δ*(-(δ⁻¹ * ‖j v-j u‖^2)) at hd
  rw [mul_neg,←mul_assoc,mul_inv_cancel₀ hδ.ne',one_mul] at hd
  have hs := ClosedFormAssociation.energy_nonneg j hj (v-u)
  rw [diagonal_sub] at hs
  have ht := ClosedFormAssociation.energy_nonneg j hj (v+u)
  rw [diagonal_add] at ht
  have hsq := sq_nonneg ‖j v-j u‖
  have hE := ClosedFormAssociation.energy_nonneg j hj v
  have hp : 0 ≤ δ*(E v v - 2*E v u + E u u) := mul_nonneg hδ.le hs
  have hvu : δ*E v v ≤ δ*E u u := by nlinarith
  have hdecay := le_of_mul_le_mul_left hvu hδ
  refine ⟨v,hv,hdecay,?_,?_⟩
  · linarith [mul_nonneg hδ.le hE]
  · rw [diagonal_sub]
    linarith

end BCCK.AssociatedResolventVariation
