module

public import PAM.TransitionOperator
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The bounded-operator heat evolution

The exponential uses real scalar multiplication in the Banach algebra of continuous
complex linear endomorphisms of the existing weighted Hilbert space. Algebraic laws,
operator-norm regularity, and the evolution equation hold for every real time.
Contraction for nonnegative time is established separately.
-/

@[expose] public section

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.algebra with norm_smul_le := norm_smul_le }

local instance : NormedAlgebra ℚ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.algebra with norm_smul_le := norm_smul_le }

/-- The bounded-operator exponential of the original generator, defined at every real time. -/
def heatOperator (t : ℝ) : G.Hilbert →L[ℂ] G.Hilbert :=
  NormedSpace.exp (t • G.laplacianOperator)

/-- At zero the heat operator is the identity on the entire weighted Hilbert space. -/
@[simp] theorem heatOperator_zero : G.heatOperator 0 = ContinuousLinearMap.id ℂ G.Hilbert := by
  simp only [heatOperator, zero_smul ℝ G.laplacianOperator,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- The heat operators satisfy the semigroup law for all real times. -/
theorem heatOperator_add (s t : ℝ) :
    G.heatOperator (s + t) = (G.heatOperator s).comp (G.heatOperator t) := by
  unfold heatOperator
  have hc : Commute (s • G.laplacianOperator) (t • G.laplacianOperator) := by
    change (s • G.laplacianOperator).comp (t • G.laplacianOperator) =
      (t • G.laplacianOperator).comp (s • G.laplacianOperator)
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.map_smul_of_tower, smul_smul, mul_comm s t]
  rw [add_smul s t G.laplacianOperator, NormedSpace.exp_add_of_commute hc]
  rfl

/-- The bounded generator commutes with every heat operator. -/
theorem laplacianOperator_commute_heatOperator (t : ℝ) :
    Commute G.laplacianOperator (G.heatOperator t) := by
  apply Commute.exp_right
  change G.laplacianOperator.comp (t • G.laplacianOperator) =
    (t • G.laplacianOperator).comp G.laplacianOperator
  apply ContinuousLinearMap.ext
  intro u
  exact G.laplacianOperator.map_smul_of_tower t (G.laplacianOperator u)

/-- The evolution derivative is taken in operator norm, with real time. -/
theorem heatOperator_hasDerivAt (t : ℝ) :
    HasDerivAt G.heatOperator (G.laplacianOperator.comp (G.heatOperator t)) t := by
  exact hasDerivAt_exp_smul_const' G.laplacianOperator t

/-- The same norm derivative can be written with the generator on the right. -/
theorem heatOperator_hasDerivAt_right (t : ℝ) :
    HasDerivAt G.heatOperator ((G.heatOperator t).comp G.laplacianOperator) t := by
  exact hasDerivAt_exp_smul_const G.laplacianOperator t

/-- At zero the operator-norm derivative is exactly the existing generator. -/
theorem heatOperator_hasDerivAt_zero : HasDerivAt G.heatOperator G.laplacianOperator 0 := by
  simpa using G.heatOperator_hasDerivAt 0

/-- The real-time operator-valued map is differentiable in operator norm everywhere. -/
theorem differentiable_heatOperator : Differentiable ℝ G.heatOperator :=
  fun t ↦ (G.heatOperator_hasDerivAt t).differentiableAt

/-- The operator-valued heat evolution is continuous in operator norm. -/
theorem continuous_heatOperator : Continuous G.heatOperator :=
  G.differentiable_heatOperator.continuous

/-- The operator-norm derivative is continuous in real time. -/
theorem continuous_deriv_heatOperator : Continuous (deriv G.heatOperator) := by
  have h : deriv G.heatOperator = fun t ↦ G.laplacianOperator.comp (G.heatOperator t) :=
    funext (fun t ↦ (G.heatOperator_hasDerivAt t).deriv)
  rw [h]
  exact continuous_const.clm_comp G.continuous_heatOperator

/-- The operator-valued heat evolution is continuously differentiable in operator norm. -/
theorem contDiff_one_heatOperator : ContDiff ℝ 1 G.heatOperator :=
  contDiff_one_iff_deriv.mpr ⟨G.differentiable_heatOperator, G.continuous_deriv_heatOperator⟩

/-- Strong continuity follows from operator-norm continuity. -/
theorem continuous_heatOperator_apply (u : G.Hilbert) :
    Continuous (fun t : ℝ ↦ G.heatOperator t u) :=
  G.continuous_heatOperator.clm_apply continuous_const

/-- Every initial vector gives a differentiable solution of the original Hilbert evolution. -/
theorem heatOperator_apply_hasDerivAt (u : G.Hilbert) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ G.heatOperator s u)
      (G.laplacianOperator (G.heatOperator t u)) t := by
  exact ((ContinuousLinearMap.apply ℂ G.Hilbert u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (G.heatOperator_hasDerivAt t)

/-- The solution from every initial vector is continuously differentiable on all real times. -/
theorem contDiff_one_heatOperator_apply (u : G.Hilbert) :
    ContDiff ℝ 1 (fun t : ℝ ↦ G.heatOperator t u) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t ↦ (G.heatOperator_apply_hasDerivAt u t).differentiableAt, ?_⟩
  have h : deriv (fun t : ℝ ↦ G.heatOperator t u) =
      fun t ↦ G.laplacianOperator (G.heatOperator t u) :=
    funext (fun t ↦ (G.heatOperator_apply_hasDerivAt u t).deriv)
  rw [h]
  exact G.laplacianOperator.continuous.comp (G.continuous_heatOperator_apply u)

/-- Every initial vector is attained at time zero. -/
@[simp] theorem heatOperator_zero_apply (u : G.Hilbert) : G.heatOperator 0 u = u := by
  simp

end

end PAM.LocallyFiniteGraph.WeightedGraph
