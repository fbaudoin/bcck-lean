module
public import BCCK.ClosedHalfLineClosedForm
public import BCCK.NestedIntervalReflectedUsual
public import BCCK.SourceHuntProperAssociation

/-! # Association of the folded Gaussian Hunt law with its actual closed form -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineHunt

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity NestedIntervalReflectedMarkov
open ClosedHalfLineHeatKernel
local notation "X" => HalfLine
local notation "ν" => ClosedHalfLineLebesgue.measure
local notation "q" => imageKernel

theorem density (t : ℝ≥0) (ht : 0 < t) (x : X) (A : Set X) (hA : MeasurableSet A) :
    (law x).real (state t ⁻¹' A) = ∫ y in A, q t x y ∂ν := by
  have h := Measure.map_apply (μ := law x) (measurable_state t) hA
  change (law x).map (fun a : HalfPath ↦ a t) A = _ at h
  rw [marginal] at h
  rw [Measure.real, ← h, ← Measure.real]
  exact transition_density t ht x A hA

/-- The continuous folded path law with its original heat density at every start. -/
def transitionData : SourceHeatKernelProperties.TransitionData ν q HalfPath where
  law := law
  probability := fun x ↦ inferInstanceAs (IsProbabilityMeasure (law x))
  path := state
  measurable_path := measurable_state
  filtration := filtration
  density := density
  strong := StrongMarkovStateProperty.finiteStoppingDensity_of_state ν law filtration
    state measurable_state (fun t ↦ q t) density strongMarkov

/-- The original folded path averages realize the reflected heat operators as continuous versions. -/
theorem proper_association (u : ℝ≥0) (hu : 0 < u) (f : Lp ℝ 2 ν) :
    Continuous (fun x ↦ ∫ a, f (state u a) ∂law x) ∧
      (semigroup.operator u f : X → ℝ) =ᵐ[ν] (fun x ↦ ∫ a, f (state u a) ∂law x) :=
  SourceHuntProperAssociation.proper_association ν q properties transitionData
    semigroup continuousOn_kernel u hu f

end BCCK.ClosedHalfLineHunt
