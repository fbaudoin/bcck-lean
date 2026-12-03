module
public import BCCK.DyadicPathMeasurable
public import BCCK.GasketContinuousDiffusionLaw

/-! # The canonical all-start gasket path law is a Markov kernel into continuous paths -/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketMeasurablePathKernel
open GasketDilationSpace GasketContinuousDiffusionLaw GasketTransition
open DyadicGridLaw DyadicPathMeasurable

theorem measurable_pathLaw : Measurable (fun x : Space ↦ (pathLaw x : Measure C(ℝ≥0,Space))) := by
  let (x : Space) : IsProbabilityMeasure (pathLaw x : Measure C(ℝ≥0,Space)) :=
    (pathLaw x).property
  apply measurable_of_grids
  intro n
  have he (x : Space) : (pathLaw x : Measure C(ℝ≥0,Space)).map (grid n) =
      gridLaw transition x n := full_grid_marginal x n
  simp only [he]
  exact (Kernel.traj (X := fun _ ↦ Space) (DiscreteMarkovGrid.step (transition (mesh n))) 0).measurable
    |>.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)

/-- The same probability measures, now packaged as a measurable all-start kernel. -/
def law : Kernel Space C(ℝ≥0,Space) :=
  ⟨fun x ↦ pathLaw x,measurable_pathLaw⟩

instance : IsMarkovKernel law where
  isProbabilityMeasure x := (pathLaw x).property

theorem law_apply (x : Space) : law x = pathLaw x := rfl

end BCCK.GasketMeasurablePathKernel
