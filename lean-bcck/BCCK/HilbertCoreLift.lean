module
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Actual linear isometric core lifts and their complete-energy extension

Injectivity of the actual target ambient inclusion makes genuine equal-norm
lifts additive and homogeneous. The resulting actual linear isometry extends
to the core completion with the SAME ambient values and no hidden kernel.
This generic helper asserts no source core or canonical part identification.
-/

@[expose] public section
open UniformSpace
noncomputable section
namespace BCCK.HilbertCoreLift
variable {V W H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  (j : V →L[ℝ] H) (k : W →L[ℝ] H) (hk : Function.Injective k)
  (he : ∀ u : V, ∃ v : W, k v = j u ∧ ‖v‖ = ‖u‖)

/-- The actual ambient/equal-norm lift chosen from the proved existence statement. -/
def lift (u : V) : W := Classical.choose (he u)
/-- The chosen lift has exactly its prescribed ambient value. -/
theorem lift_ambient (u : V) : k (lift j k he u) = j u := (Classical.choose_spec (he u)).1
/-- The chosen lift preserves the genuine core norm. -/
theorem norm_lift (u : V) : ‖lift j k he u‖ = ‖u‖ := (Classical.choose_spec (he u)).2

/-- Injectivity of the ambient inclusion proves real linearity of the actual lift. -/
def embedding : V →ₗᵢ[ℝ] W where
  toFun := lift j k he
  map_add' u v := hk (by simp only [map_add,lift_ambient])
  map_smul' a u := hk (by simp only [map_smul,lift_ambient,RingHom.id_apply])
  norm_map' := norm_lift j k he

variable [CompleteSpace W] [CompleteSpace H]

/-- The completion extension retains the actual ambient representation. -/
theorem completed_ambient (u : Completion V) :
    k ((embedding j k hk he).fromCompletion u) = j.fromCompletion u := by
  refine Completion.induction_on u
    (isClosed_eq (k.continuous.comp (embedding j k hk he).fromCompletion.continuous)
      j.fromCompletion.continuous) ?_
  intro v
  rw [LinearIsometry.fromCompletion_apply_coe,ContinuousLinearMap.fromCompletion_apply_coe]
  exact lift_ambient j k he v

include hk he in
/-- A hidden vector cannot occur in the completed ambient core inclusion. -/
theorem injective_completed_ambient : Function.Injective j.fromCompletion := by
  intro u v huv
  apply (embedding j k hk he).fromCompletion.injective
  apply hk
  rw [completed_ambient,completed_ambient]
  exact huv
end BCCK.HilbertCoreLift
