module
public import BCCK.ClosedFormAssociation
public import BCCK.ResolventEnergyBound
/-! # The actual completed inverse-range energy has its genuine full weak graph

Its inclusion adjoint is the already constructed resolvent energy vector.
The full weak associated-generator relation is therefore the actual unbounded
inverse-range graph. No resolvent factorization or target graph is assumed.
-/

@[expose] public section
open UniformSpace
open scoped InnerProductSpace
noncomputable section
namespace BCCK.EnergyWeakAssociation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (R : H →L[ℝ] H) (hi : Function.Injective R)
  (hs : ∀ u v, inner ℝ (R u) v = inner ℝ u (R v))
  (hn : ∀ u : SymmetricResolventOperator.domain R,
    inner ℝ (u : H) (SymmetricResolventOperator.operator R hi u) ≤ 0)
local notation "F" => Completion (ResolventEnergySpace.Space R hi hs hn)
local notation "j" => ResolventEnergySpace.completedInclusion R hi hs hn

/-- The original inclusion adjoint is EXACTLY the actual resolvent energy vector. -/
theorem adjoint_eq_vector (f : H) :
    (j).adjoint f = ResolventEnergyBound.vector R hi hs hn f := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (ResolventEnergySpace.inner_resolventVector R hi hs hn f v).symm

/-- The FULL weak associated-generator graph is the actual inverse-range generator graph. -/
theorem weakGraph_iff (f a : H) : ClosedFormAssociation.WeakGraph j f a ↔
    (f,a) ∈ (SymmetricResolventOperator.operator R hi).graph := by
  rw [ClosedFormAssociation.weakGraph_iff,adjoint_eq_vector,
    ResolventEnergyBound.inclusion_vector,SymmetricResolventOperator.mem_graph_iff]
end BCCK.EnergyWeakAssociation
