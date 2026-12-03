module
public import BCCK.SymmetricResolventOperator

/-! # Operator-domain energy of an actual symmetric inverse-range generator

The genuine partial operator defines a bilinear energy. Its shifted energy
characterizes the given resolvent uniquely on the actual generator domain.
A derived nonpositive generator gives energy positivity and norm coercivity.
This is not a closed-form construction or a capacity/Dirichlet part identification.
-/

@[expose] public section

open scoped InnerProductSpace
noncomputable section
namespace BCCK.ResolventForm
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (R : H →L[ℝ] H) (hi : Function.Injective R)
local notation "D" => SymmetricResolventOperator.domain R
local notation "A" => SymmetricResolventOperator.operator R hi

def energy (u v : D) : ℝ := -inner ℝ (A u) (v : H)
def shifted (u v : D) : ℝ := inner ℝ (u : H) (v : H) + energy R hi u v

theorem shifted_eq (u v : D) : shifted R hi u v =
    inner ℝ (SymmetricResolventOperator.preimage R hi u) (v : H) := by
  simp only [shifted, energy, SymmetricResolventOperator.operator_apply, inner_sub_left]
  ring

theorem energy_add_left (u v w : D) :
    energy R hi (u+v) w = energy R hi u w + energy R hi v w := by
  simp [energy, SymmetricResolventOperator.operator_apply, map_add, inner_add_left,
    inner_sub_left]; ring

theorem energy_smul_left (a : ℝ) (u v : D) :
    energy R hi (a • u) v = a * energy R hi u v := by
  simp [energy, SymmetricResolventOperator.operator_apply, map_smul, inner_smul_left,
    inner_sub_left]; ring

theorem energy_add_right (u v w : D) :
    energy R hi u (v+w) = energy R hi u v + energy R hi u w := by
  simp [energy, inner_add_right]; ring

theorem energy_smul_right (a : ℝ) (u v : D) :
    energy R hi u (a • v) = a * energy R hi u v := by
  simp [energy, inner_smul_right]

/-- The actual bilinear operator-domain energy; no form-domain completion is asserted. -/
def bilinear : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (energy R hi) (energy_add_left R hi)
    (by intro a u v; simpa only [smul_eq_mul] using energy_smul_left R hi a u v)
    (energy_add_right R hi)
    (by intro a u v; simpa only [smul_eq_mul] using energy_smul_right R hi a u v)

variable (hs : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))
include hs in
theorem energy_symm (u v : D) : energy R hi u v = energy R hi v u := by
  rw [energy, energy, SymmetricResolventOperator.inner_operator R hi hs]
  rw [real_inner_comm]

include hs in
theorem shifted_symm (u v : D) : shifted R hi u v = shifted R hi v u := by
  rw [shifted, shifted, energy_symm R hi hs, real_inner_comm]

theorem energy_nonneg (hn : ∀ u : D, inner ℝ (u : H) (A u) ≤ 0) (u : D) :
    0 ≤ energy R hi u u := by
  have h := hn u
  rw [energy, real_inner_comm]
  exact neg_nonneg.mpr h

theorem shifted_coercive (hn : ∀ u : D, inner ℝ (u : H) (A u) ≤ 0) (u : D) :
    ‖(u : H)‖ ^ 2 ≤ shifted R hi u u := by
  have h := energy_nonneg R hi hn u
  simp only [shifted, real_inner_self_eq_norm_sq]
  linarith

theorem shifted_resolvent (f : H) (v : D) :
    shifted R hi ⟨R f, ⟨f,rfl⟩⟩ v = inner ℝ f (v : H) := by
  rw [shifted_eq, SymmetricResolventOperator.preimage_resolvent]

include hs in
theorem variational_iff (f : H) (u : D) :
    (∀ v : D, shifted R hi u v = inner ℝ f (v : H)) ↔ (u : H) = R f := by
  constructor
  · intro h
    apply ext_inner_right ℝ
    intro x
    have he := h ⟨R x,⟨x,rfl⟩⟩
    rw [shifted_eq] at he
    rw [←hs, SymmetricResolventOperator.resolvent_preimage] at he
    rw [hs]
    exact he
  · intro h
    have hu : u = ⟨R f, ⟨f,rfl⟩⟩ := Subtype.ext h
    rw [hu]
    exact shifted_resolvent R hi f
end BCCK.ResolventForm
