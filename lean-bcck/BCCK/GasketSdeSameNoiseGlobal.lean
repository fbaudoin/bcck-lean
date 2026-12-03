module

public import BCCK.FiniteDirectedVolterraLiteralSolution
public import BCCK.FiniteVolterraSmallLength
public import BCCK.GasketSdeLiteralDrift
public import BCCK.GasketSdeOriginalDriverIntegral

/-! # The global signed mesh system in the actual gasket Brownian realization -/

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
set_option maxRecDepth 4096

namespace BCCK.GasketSdeSameNoiseGlobal

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

open GasketIsonormalDrivers GasketSdePredictableFixedPoint

theorem exists_step (β : ℝ) :
    ∃ c : ℝ≥0, 0 < c ∧ (c:ℝ)*(∑ i, ∑ j, |coefficient i j|) +
      Real.sqrt c * (∑ i, |sigma β i|) < 1 :=
  FiniteVolterraSmallLength.exists_positive _ _
    (Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ abs_nonneg (coefficient i j))))
    (Finset.sum_nonneg (fun i _ ↦ abs_nonneg (sigma β i)))

def step (β : ℝ) : ℝ≥0 := (exists_step β).choose

theorem step_pos (β : ℝ) : 0 < step β := (exists_step β).choose_spec.1

def componentDrift (i : Vertex) (v : Vertex → ℝ) : ℝ :=
  GasketSimulationCoefficients.drift (GasketSdeLiteralDrift.zeroExtension v) i.val

theorem componentDrift_eq (i : Vertex) (v : Vertex → ℝ) :
    componentDrift i v = ∑ j, coefficient i j * v j :=
  (GasketSdeLiteralDrift.drift_eq v i).symm.trans (coefficient_apply v i)

/-- The actual signed physical component equation at all times on one original
event, driven by the same gasket Brownian directions. -/
theorem literal_solution (β : ℝ) :
    FiniteDirectedVolterraLiteralSolution.SolutionExists noise temporalBasis (sigma β)
      direction (step β) (step_pos β) componentDrift :=
  FiniteDirectedVolterraLiteralSolution.exists_solution noise temporalBasis coefficient (sigma β)
    direction (fun i : Vertex ↦ orthonormal_direction.norm_eq_one i)
    (step β) (step_pos β) initial initial_ae (exists_step β).choose_spec.2
    componentDrift componentDrift_eq

end BCCK.GasketSdeSameNoiseGlobal
