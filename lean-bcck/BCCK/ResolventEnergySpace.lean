module
public import BCCK.ResolventForm
public import BCCK.CompletionEmbedding

/-! # Actual energy completion and proved closability of the inverse-range form

The shifted generator energy defines a genuine norm on a renamed operator
domain. Its inclusion into the original Hilbert space is contractive. The
completed inclusion is injective, proved from the actual inverse-resolvent
test identity, and has dense range. The completed nonnegative energy plus
ambient inner product equals the complete Hilbert inner product. No regular
Dirichlet core, capacity boundary condition or canonical part form is assumed.
-/

@[expose] public section

open scoped InnerProductSpace
open UniformSpace
noncomputable section
namespace BCCK.ResolventEnergySpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Space (R : H →L[ℝ] H) (hi : Function.Injective R)
    (_hs : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))
    (_hn : ∀ u : SymmetricResolventOperator.domain R,
      inner ℝ (u : H) (SymmetricResolventOperator.operator R hi u) ≤ 0) : Type _ :=
  ↥(SymmetricResolventOperator.domain R)

variable (R : H →L[ℝ] H) (hi : Function.Injective R)
  (hs : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))
  (hn : ∀ u : SymmetricResolventOperator.domain R,
    inner ℝ (u : H) (SymmetricResolventOperator.operator R hi u) ≤ 0)
local notation "V" => Space R hi hs hn
local notation "D" => SymmetricResolventOperator.domain R

instance : AddCommGroup V := inferInstanceAs (AddCommGroup D)
instance : Module ℝ V := inferInstanceAs (Module ℝ D)

def toDomain (u : V) : D := u

@[instance_reducible]
def core : InnerProductSpace.Core ℝ V where
  inner := fun u v ↦ ResolventForm.shifted R hi (toDomain R hi hs hn u)
    (toDomain R hi hs hn v)
  conj_inner_symm u v := ResolventForm.shifted_symm R hi hs
    (toDomain R hi hs hn v) (toDomain R hi hs hn u)
  re_inner_nonneg u := (sq_nonneg ‖(toDomain R hi hs hn u : H)‖).trans
    (ResolventForm.shifted_coercive R hi hn (toDomain R hi hs hn u))
  add_left u v w := by
    change ResolventForm.shifted R hi
      (toDomain R hi hs hn u + toDomain R hi hs hn v) (toDomain R hi hs hn w) = _
    simp only [ResolventForm.shifted_eq, map_add, inner_add_left]
  smul_left u v a := by
    change ResolventForm.shifted R hi
      (a • toDomain R hi hs hn u) (toDomain R hi hs hn v) = a * _
    simp only [ResolventForm.shifted_eq, map_smul, inner_smul_left, conj_trivial]
  definite u hu := by
    have h := ResolventForm.shifted_coercive R hi hn (toDomain R hi hs hn u)
    change ResolventForm.shifted R hi _ _ = 0 at hu
    rw [hu] at h
    have hz : (toDomain R hi hs hn u : H) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
    exact Subtype.ext hz

instance : NormedAddCommGroup V := (core R hi hs hn).toNormedAddCommGroup
instance : InnerProductSpace ℝ V := InnerProductSpace.ofCore (core R hi hs hn).toCore

def includeLinear : V →ₗ[ℝ] H := (SymmetricResolventOperator.domain R).subtype

theorem norm_include_le (u : V) : ‖includeLinear R hi hs hn u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [@norm_sq_eq_re_inner ℝ V _ _ _]
  exact ResolventForm.shifted_coercive R hi hn u

def inclusion : V →L[ℝ] H := (includeLinear R hi hs hn).mkContinuous 1
  (fun u ↦ by simpa only [one_mul] using norm_include_le R hi hs hn u)

def test (v : V) : H := SymmetricResolventOperator.preimage R hi v

theorem inner_test (u v : V) :
    inner ℝ u v = inner ℝ (inclusion R hi hs hn u) (test R hi hs hn v) := by
  change ResolventForm.shifted R hi (toDomain R hi hs hn u) (toDomain R hi hs hn v) =
    inner ℝ (toDomain R hi hs hn u : H)
      (SymmetricResolventOperator.preimage R hi (toDomain R hi hs hn v))
  rw [ResolventForm.shifted_symm R hi hs, ResolventForm.shifted_eq, real_inner_comm]

variable [CompleteSpace H]

def completedInclusion : Completion V →L[ℝ] H := (inclusion R hi hs hn).fromCompletion

theorem injective_completedInclusion : Function.Injective (completedInclusion R hi hs hn) :=
  CompletionEmbedding.injective_extension (inclusion R hi hs hn) (test R hi hs hn)
    (inner_test R hi hs hn)

theorem completedInclusion_coe (u : V) :
    completedInclusion R hi hs hn (u : Completion V) = (toDomain R hi hs hn u : H) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

theorem norm_completedInclusion_le (u : Completion V) :
    ‖completedInclusion R hi hs hn u‖ ≤ ‖u‖ := by
  refine Completion.induction_on u (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [completedInclusion_coe, Completion.norm_coe]
  exact norm_include_le R hi hs hn a

theorem denseRange_completedInclusion : DenseRange (completedInclusion R hi hs hn) := by
  change Dense (Set.range (completedInclusion R hi hs hn))
  apply (SymmetricResolventOperator.dense_domain R hi hs).mono
  intro x hx
  let u : V := ⟨x,hx⟩
  exact ⟨(u : Completion V), completedInclusion_coe R hi hs hn u⟩

def completedEnergy (u v : Completion V) : ℝ :=
  inner ℝ u v - inner ℝ (completedInclusion R hi hs hn u) (completedInclusion R hi hs hn v)

theorem completedEnergy_symm (u v : Completion V) :
    completedEnergy R hi hs hn u v = completedEnergy R hi hs hn v u := by
  simp only [completedEnergy, real_inner_comm]

theorem completedEnergy_add_left (u v w : Completion V) :
    completedEnergy R hi hs hn (u+v) w =
      completedEnergy R hi hs hn u w + completedEnergy R hi hs hn v w := by
  simp only [completedEnergy, inner_add_left, map_add]
  ring

theorem completedEnergy_smul_left (a : ℝ) (u v : Completion V) :
    completedEnergy R hi hs hn (a • u) v = a * completedEnergy R hi hs hn u v := by
  simp only [completedEnergy, inner_smul_left, map_smul, conj_trivial]
  ring

theorem completedEnergy_nonneg (u : Completion V) : 0 ≤ completedEnergy R hi hs hn u u := by
  have h := norm_completedInclusion_le R hi hs hn u
  rw [completedEnergy, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h)

theorem completedEnergy_coe (u v : V) :
    completedEnergy R hi hs hn (u : Completion V) (v : Completion V) =
      ResolventForm.energy R hi (toDomain R hi hs hn u) (toDomain R hi hs hn v) := by
  rw [completedEnergy, Completion.inner_coe, completedInclusion_coe, completedInclusion_coe]
  change ResolventForm.shifted R hi _ _ - _ = _
  rw [ResolventForm.shifted]
  ring

theorem shifted_completedEnergy (u v : Completion V) :
    inner ℝ (completedInclusion R hi hs hn u) (completedInclusion R hi hs hn v) +
      completedEnergy R hi hs hn u v = inner ℝ u v := by
  rw [completedEnergy]
  ring

/-- The same actual resolvent vector, now regarded in the energy core. -/
def resolventVector (f : H) : V := ⟨R f, ⟨f,rfl⟩⟩

theorem inner_resolventVector (f : H) (v : Completion V) :
    inner ℝ (resolventVector R hi hs hn f : Completion V) v =
      inner ℝ f (completedInclusion R hi hs hn v) := by
  refine Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  rw [Completion.inner_coe, completedInclusion_coe]
  exact ResolventForm.shifted_resolvent R hi f (toDomain R hi hs hn a)

/-- Exact weak resolvent characterization on the entire completed energy space. -/
theorem variational_completed_iff (f : H) (u : Completion V) :
    (∀ v : Completion V, inner ℝ u v = inner ℝ f (completedInclusion R hi hs hn v)) ↔
      u = (resolventVector R hi hs hn f : Completion V) := by
  constructor
  · intro hu
    apply ext_inner_right ℝ
    intro v
    rw [hu, inner_resolventVector]
  · rintro rfl
    exact inner_resolventVector R hi hs hn f

end BCCK.ResolventEnergySpace
