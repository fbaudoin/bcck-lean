module
public import BCCK.SemigroupEnergyLimit
public import BCCK.ClosedFormAssociation

/-! # The signed off-diagonal energy limit for the originally associated form -/

@[expose] public section
open Filter
open scoped Topology NNReal InnerProductSpace
noncomputable section

namespace BCCK.SemigroupPolarizedEnergyLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)

local notation "W" => SemigroupClosedEnergy.Space T hc hcon hsym hadd hzero
local notation "ι" => SemigroupClosedEnergy.inclusion T hc hcon hsym hadd hzero
local notation "E" => SemigroupClosedEnergy.energy T hc hcon hsym hadd hzero
local notation "P" => SemigroupEnergyLimit.pairing T

theorem tendsto_pairing (u v : W) :
    Tendsto (fun t : ℝ ↦ P t (ι u) (ι v)) (𝓝[>] 0) (𝓝 (E u v)) := by
  have hp (w : W) := SemigroupEnergyLimit.tendsto_finiteEnergy T hc hcon hsym hadd hzero w
  simp only [← SemigroupEnergyLimit.pairing_self] at hp
  have h := (((hp (u + v)).sub (hp u)).sub (hp v)).div_const 2
  have he : (E (u + v) (u + v) - E u u - E v v) / 2 = E u v := by
    change ((inner ℝ (u + v) (u + v) - inner ℝ (ι (u + v)) (ι (u + v))) -
        (inner ℝ u u - inner ℝ (ι u) (ι u)) -
        (inner ℝ v v - inner ℝ (ι v) (ι v))) / 2 =
      inner ℝ u v - inner ℝ (ι u) (ι v)
    simp only [map_add, inner_add_left, inner_add_right]
    rw [real_inner_comm v u, real_inner_comm (ι v) (ι u)]
    ring
  rw [he] at h
  convert h using 1
  ext t
  have hsym' := SemigroupEnergyLimit.pairing_symm T hsym t (ι v) (ι u)
  unfold SemigroupEnergyLimit.pairing at hsym' ⊢
  simp only [map_add, add_sub_add_comm, smul_add, inner_add_left, inner_add_right]
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] H) (hj : Function.Injective j)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)

include hc hcon hsym hadd hzero hj hassoc in
/-- The same finite-time pairing converges on the originally supplied closed form. -/
theorem given_tendsto_pairing (u v : V) :
    Tendsto (fun t : ℝ ↦ P t (j u) (j v)) (𝓝[>] 0)
      (𝓝 (ClosedFormAssociation.energy j u v)) := by
  obtain ⟨u', rfl⟩ :=
    ClosedFormAssociation.surjective_completedIsometry j T hc hcon hadd hzero hassoc hsym hj u
  obtain ⟨v', rfl⟩ :=
    ClosedFormAssociation.surjective_completedIsometry j T hc hcon hadd hzero hassoc hsym hj v
  rw [ClosedFormAssociation.completed_ambient, ClosedFormAssociation.completed_ambient,
    ClosedFormAssociation.completed_energy]
  exact tendsto_pairing T hc hcon hsym hadd hzero u' v'

end BCCK.SemigroupPolarizedEnergyLimit
