module

public import PAM.BoundedGenerator
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The bounded physical generator exponential at all real times

The Banach space is exactly `G.Bounded`, with unscaled physical coordinates and the
supremum norm. The exponential of its original normalized generator has operator-norm
and strong continuously differentiable evolution. Its nonnegative restriction is
identified with the existing physical kernel action in `BoundedHeatExponential`.
-/

@[expose] public section

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Bounded →L[ℂ] G.Bounded) :=
  { ContinuousLinearMap.algebra with norm_smul_le := norm_smul_le }

local instance : NormedAlgebra ℚ (G.Bounded →L[ℂ] G.Bounded) :=
  { ContinuousLinearMap.algebra with norm_smul_le := norm_smul_le }

/-- The bounded-operator exponential of the original generator, defined at every real time. -/
def boundedExponential (t : ℝ) : G.Bounded →L[ℂ] G.Bounded :=
  NormedSpace.exp (t • G.boundedLaplacianOperator)

/-- At zero the heat operator is the identity on the entire bounded physical space. -/
@[simp] theorem boundedExponential_zero :
    G.boundedExponential 0 = ContinuousLinearMap.id ℂ G.Bounded := by
  simp only [boundedExponential, zero_smul ℝ G.boundedLaplacianOperator,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- The heat operators satisfy the semigroup law for all real times. -/
theorem boundedExponential_add (s t : ℝ) :
    G.boundedExponential (s + t) = (G.boundedExponential s).comp (G.boundedExponential t) := by
  unfold boundedExponential
  have hc : Commute (s • G.boundedLaplacianOperator) (t • G.boundedLaplacianOperator) := by
    change (s • G.boundedLaplacianOperator).comp (t • G.boundedLaplacianOperator) =
      (t • G.boundedLaplacianOperator).comp (s • G.boundedLaplacianOperator)
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.map_smul_of_tower, smul_smul, mul_comm s t]
  rw [add_smul s t G.boundedLaplacianOperator, NormedSpace.exp_add_of_commute hc]
  rfl

/-- The bounded generator commutes with every heat operator. -/
theorem boundedLaplacianOperator_commute_boundedExponential (t : ℝ) :
    Commute G.boundedLaplacianOperator (G.boundedExponential t) := by
  apply Commute.exp_right
  change G.boundedLaplacianOperator.comp (t • G.boundedLaplacianOperator) =
    (t • G.boundedLaplacianOperator).comp G.boundedLaplacianOperator
  apply ContinuousLinearMap.ext
  intro u
  exact G.boundedLaplacianOperator.map_smul_of_tower t (G.boundedLaplacianOperator u)

/-- The evolution derivative is taken in operator norm, with real time. -/
theorem boundedExponential_hasDerivAt (t : ℝ) :
    HasDerivAt G.boundedExponential
      (G.boundedLaplacianOperator.comp (G.boundedExponential t)) t := by
  exact hasDerivAt_exp_smul_const' G.boundedLaplacianOperator t

/-- The same norm derivative can be written with the generator on the right. -/
theorem boundedExponential_hasDerivAt_right (t : ℝ) :
    HasDerivAt G.boundedExponential
      ((G.boundedExponential t).comp G.boundedLaplacianOperator) t := by
  exact hasDerivAt_exp_smul_const G.boundedLaplacianOperator t

/-- At zero the operator-norm derivative is exactly the existing generator. -/
theorem boundedExponential_hasDerivAt_zero :
    HasDerivAt G.boundedExponential G.boundedLaplacianOperator 0 := by
  simpa using G.boundedExponential_hasDerivAt 0

/-- The real-time operator-valued map is differentiable in operator norm everywhere. -/
theorem differentiable_boundedExponential : Differentiable ℝ G.boundedExponential :=
  fun t ↦ (G.boundedExponential_hasDerivAt t).differentiableAt

/-- The operator-valued heat evolution is continuous in operator norm. -/
theorem continuous_boundedExponential : Continuous G.boundedExponential :=
  G.differentiable_boundedExponential.continuous

/-- The operator-norm derivative is continuous in real time. -/
theorem continuous_deriv_boundedExponential : Continuous (deriv G.boundedExponential) := by
  have h : deriv G.boundedExponential =
      fun t ↦ G.boundedLaplacianOperator.comp (G.boundedExponential t) :=
    funext (fun t ↦ (G.boundedExponential_hasDerivAt t).deriv)
  rw [h]
  exact continuous_const.clm_comp G.continuous_boundedExponential

/-- The operator-valued heat evolution is continuously differentiable in operator norm. -/
theorem contDiff_one_boundedExponential : ContDiff ℝ 1 G.boundedExponential :=
  contDiff_one_iff_deriv.mpr
    ⟨G.differentiable_boundedExponential, G.continuous_deriv_boundedExponential⟩

/-- Strong continuity follows from operator-norm continuity. -/
theorem continuous_boundedExponential_apply (u : G.Bounded) :
    Continuous (fun t : ℝ ↦ G.boundedExponential t u) :=
  G.continuous_boundedExponential.clm_apply continuous_const

/-- Every initial vector gives a differentiable solution of the original bounded evolution. -/
theorem boundedExponential_apply_hasDerivAt (u : G.Bounded) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G.boundedExponential s u)
      (G.boundedLaplacianOperator (G.boundedExponential t u)) t := by
  exact ((ContinuousLinearMap.apply ℂ G.Bounded u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (G.boundedExponential_hasDerivAt t)

/-- The solution from every initial vector is continuously differentiable on all real times. -/
theorem contDiff_one_boundedExponential_apply (u : G.Bounded) :
    ContDiff ℝ 1 (fun t : ℝ ↦ G.boundedExponential t u) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t ↦ (G.boundedExponential_apply_hasDerivAt u t).differentiableAt, ?_⟩
  have h : deriv (fun t : ℝ ↦ G.boundedExponential t u) =
      fun t ↦ G.boundedLaplacianOperator (G.boundedExponential t u) :=
    funext (fun t ↦ (G.boundedExponential_apply_hasDerivAt u t).deriv)
  rw [h]
  exact G.boundedLaplacianOperator.continuous.comp (G.continuous_boundedExponential_apply u)

/-- Every initial vector is attained at time zero. -/
@[simp] theorem boundedExponential_zero_apply (u : G.Bounded) :
    G.boundedExponential 0 u = u := by
  simp

end

end PAM.LocallyFiniteGraph.WeightedGraph
