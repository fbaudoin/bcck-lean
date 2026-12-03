module
public import BCCK.ClosedFormAssociation
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The canonical shifted resolvent and generator of an actual closed form -/

@[expose] public section
open Set
open scoped InnerProductSpace
noncomputable section

namespace BCCK.ClosedFormResolvent

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H)

/-- Riesz representation of the shifted form gives the actual resolvent. -/
def resolvent : H →L[ℝ] H := j.comp j.adjoint

theorem positive : (resolvent j).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint j

theorem norm_le_one (hj : ∀ v, ‖j v‖ ≤ ‖v‖) : ‖resolvent j‖ ≤ 1 := by
  have hj' : ‖j‖ ≤ 1 := j.opNorm_le_bound (by norm_num) (fun v ↦ by simpa only [one_mul] using hj v)
  have hja : ‖j.adjoint‖ = ‖j‖ := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := H)).norm_map j
  unfold resolvent
  calc
    ‖j.comp j.adjoint‖ ≤ ‖j‖ * ‖j.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 := by rw [hja]; simpa only [one_mul] using mul_le_mul hj' hj' (norm_nonneg j) zero_le_one

theorem injective (hd : DenseRange j) : Function.Injective (resolvent j) := by
  apply LinearMap.ker_eq_bot.mp
  change (resolvent j).ker = ⊥
  rw [resolvent,j.ker_self_comp_adjoint,← j.orthogonal_range,
    ← Submodule.topologicalClosure_eq_top_iff]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mp hd

/-- The actual negative generator on the range of the shifted resolvent. -/
def generator (hd : DenseRange j) : H →ₗ.[ℝ] H :=
  SymmetricResolventOperator.operator (resolvent j) (injective j hd)

theorem generator_dense (hd : DenseRange j) : Dense ((generator j hd).domain : Set H) :=
  SymmetricResolventOperator.dense_domain (resolvent j) (injective j hd)
    (positive j).inner_left_eq_inner_right

theorem weak_graph (hd : DenseRange j) (f a : H) :
    (f,a) ∈ (generator j hd).graph ↔ ClosedFormAssociation.WeakGraph j f a :=
  (SymmetricResolventOperator.mem_graph_iff (resolvent j) (injective j hd) (f,a)).trans
    (ClosedFormAssociation.weakGraph_iff j f a).symm

theorem closed_graph (hd : DenseRange j) : (generator j hd).IsClosed :=
  SymmetricResolventOperator.isClosed_operator (resolvent j) (injective j hd)

end BCCK.ClosedFormResolvent
