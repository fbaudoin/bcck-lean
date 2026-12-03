module
public import BCCK.ClosedFormAssociation

/-! # Weak association for the actual semigroup energy completion -/

@[expose] public section
open Set UniformSpace
open scoped NNReal InnerProductSpace
noncomputable section

namespace BCCK.SemigroupFormWeakGraph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)

local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "ri" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "rs" => SymmetricSemigroupResolvent.inner_operator T hc hcon hsym
local notation "rn" => SemigroupClosedEnergy.coreSign T hc hcon hsym hadd hzero
local notation "V" => ResolventEnergySpace.Space R ri rs rn
local instance : NormedAddCommGroup V :=
  ResolventEnergySpace.instNormedAddCommGroupSpace R ri rs rn
local instance : InnerProductSpace ℝ V :=
  ResolventEnergySpace.instInnerProductSpaceRealSpace R ri rs rn

local notation "j" => ResolventEnergySpace.completedInclusion R ri rs rn

/-- The adjoint of the original inclusion is the actual resolvent in the shifted form space. -/
theorem adjoint_apply (f : H) :
    (ContinuousLinearMap.adjoint j) f = (ResolventEnergySpace.resolventVector R ri rs rn f : Completion V) := by
  apply (ResolventEnergySpace.variational_completed_iff R ri rs rn _ _).mp
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- The projected actual form-space resolvent is exactly the original Laplace resolvent. -/
theorem inclusion_adjoint (f : H) : j ((ContinuousLinearMap.adjoint j) f) = R f := by
  rw [adjoint_apply T hc hcon hsym hadd hzero, ResolventEnergySpace.completedInclusion_coe]
  rfl

/-- The entire weak generator graph of the completed form is the right-derivative
graph of the original semigroup. -/
theorem associated (f a : H) :
    ClosedFormAssociation.WeakGraph j f a ↔ SemigroupGeneratorGraph.HasRightDerivative T f a := by
  rw [ClosedFormAssociation.weakGraph_iff, inclusion_adjoint T hc hcon hsym hadd hzero,
    SemigroupGeneratorGraph.rightDerivative_iff_resolvent T hc hcon hadd hzero]

end BCCK.SemigroupFormWeakGraph
