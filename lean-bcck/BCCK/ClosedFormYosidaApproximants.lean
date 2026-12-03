module
public import BCCK.ClosedFormYosidaCore
public import Mathlib.Algebra.Group.Commute.Units

/-! # Commuting bounded approximations to the unbounded weak generator -/

@[expose] public section
open Filter
open scoped Topology InnerProductSpace
noncomputable section

namespace BCCK.ClosedFormYosidaApproximants
open ClosedFormYosidaResolvent

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : ∀ v, ‖j v‖ ≤ ‖v‖)

local notation "R" => ClosedFormResolvent.resolvent j
local notation "L" => (H →L[ℝ] H)
local notation "J" => small j
local notation "B" => coefficient j

omit [CompleteSpace H] in
theorem commute_inverse_right {a b : L} (h : Commute a b) (hb : IsUnit b) :
    Commute a (Ring.inverse b) := by
  obtain ⟨u,rfl⟩ := hb
  rw [Ring.inverse_unit]
  exact h.units_inv_right

theorem commute_coefficient {U : L} (h : Commute U R) (δ : ℝ) :
    Commute U (B δ) := by
  rw [coefficient_eq]
  exact ((Commute.one_right U).smul_right δ).add_right (h.smul_right (1-δ))

include hj in
theorem small_commute (δ ε : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    Commute (J δ) (J ε) := by
  have hδU := coefficient_unit j hj δ hδ hδ₁
  have hεU := coefficient_unit j hj ε hε hε₁
  have hδR := (commute_inverse_right (commute_coefficient j (Commute.refl R) δ) hδU).symm
  have hεR := (commute_inverse_right (commute_coefficient j (Commute.refl R) ε) hεU).symm
  have hδε := commute_inverse_right (commute_coefficient j hδR ε) hεU
  unfold small
  exact (hδε.mul_right hδR).mul_left (hεR.symm.mul_right (Commute.refl R))

include hj in
theorem small_symmetric (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (f g : H) :
    inner ℝ (J δ f) g = inner ℝ f (J δ g) := by
  obtain ⟨u,hu,he⟩ := small_weakGraph j hj δ hδ hδ₁ f
  obtain ⟨v,hv,hg⟩ := small_weakGraph j hj δ hδ hδ₁ g
  have h1 := he v
  have h2 := hg u
  have hs : ClosedFormAssociation.energy j u v = ClosedFormAssociation.energy j v u := by
    unfold ClosedFormAssociation.energy
    rw [real_inner_comm u v,real_inner_comm (j u) (j v)]
  rw [hs,hv,real_inner_smul_left,inner_sub_left] at h1
  rw [hu,real_inner_smul_left,inner_sub_left] at h2
  have heq := h1.symm.trans h2
  have heq' := mul_left_cancel₀ (inv_ne_zero hδ.ne') (neg_injective heq)
  rw [real_inner_comm (J δ f) (J δ g),real_inner_comm (J δ f) g] at heq'
  linarith

/-- The genuine coefficient in the Yosida approximation. -/
def step (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le_one (n : ℕ) : step n ≤ 1 := by
  unfold step
  rw [inv_le_one₀ (by positivity)]
  linarith [(show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)]

theorem step_tendsto : Tendsto step atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ (show Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop))
  exact tendsto_inv_atTop_zero.comp h

/-- The bounded approximant is formed from the exact small resolvent. -/
def approximant (n : ℕ) : L := (step n)⁻¹ • (J (step n)-1)

include hj in
theorem approximant_commute (m n : ℕ) : Commute (approximant j m) (approximant j n) := by
  have h := small_commute j hj _ _ (step_pos m) (step_le_one m) (step_pos n) (step_le_one n)
  have h' := (h.sub_right (Commute.one_right _)).sub_left
    ((Commute.one_left _).sub_right (Commute.refl (1:L)))
  exact (h'.smul_left _).smul_right _

include hj in
theorem approximant_on_graph (n : ℕ) (f a : H) (h : ClosedFormAssociation.WeakGraph j f a) :
    approximant j n f = J (step n) a := by
  change (step n)⁻¹ • (J (step n) f-f) = _
  rw [ClosedFormYosidaCore.small_on_graph j hj _ (step_pos n) (step_le_one n) _ _ h,
    smul_smul,inv_mul_cancel₀ (step_pos n).ne',one_smul]

include hj in
theorem approximant_tendsto (hd : DenseRange j) (f a : H) (h : ClosedFormAssociation.WeakGraph j f a) :
    Tendsto (fun n ↦ approximant j n f) atTop (𝓝 a) := by
  simpa only [approximant_on_graph j hj _ f a h] using
    ClosedFormYosidaCore.small_strongly_converges j hj hd step step_pos step_le_one step_tendsto a

end BCCK.ClosedFormYosidaApproximants
