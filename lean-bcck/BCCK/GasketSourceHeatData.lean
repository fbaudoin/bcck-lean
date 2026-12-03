module
public import BCCK.GasketCanonicalStrongMarkov
public import BCCK.GasketCanonicalGenerator
public import BCCK.SourceHeatKernelProperties

/-! # The original gasket semigroup and path laws in the established paper interfaces -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketSourceHeatData
open GasketDilationSpace GasketNormalizedMeasure GasketCanonicalHeat
open GasketCanonicalStrongMarkov GasketTransitionLawIntegration

local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "j" => GasketEnergyHilbert.inclusion
local notation "hd" => GasketRegularDirichletForm.dense_inclusion

/-- The paper interface uses the original unbounded operator and its exact graph. -/
def semigroupData : SourceHeatKernelProperties.SemigroupData normalized kernel where
  operator := (S).operator
  comp := (S).add
  zero := (S).zero
  continuous := (S).continuous_orbit
  generator := GasketCanonicalGenerator.generator
  selfadjoint := GasketCanonicalGenerator.selfAdjoint
  graph f a := ((S).associated f a).trans (ClosedFormResolvent.weak_graph j hd f a).symm
  kernel t ht f := by
    have h := GasketHeatKernel.operator_ae S (t:ℝ) ht f
    rwa [Real.toNNReal_coe] at h

/-- This source interface uses the canonical process on its coordinate natural filtration. -/
def transitionData : SourceHeatKernelProperties.TransitionData normalized kernel C(ℝ≥0,Space) where
  law := GasketMeasurablePathKernel.law
  probability := fun x ↦ inferInstanceAs (IsProbabilityMeasure (GasketMeasurablePathKernel.law x))
  path := state
  measurable_path := measurable_state
  filtration := filtration
  density := transition_density
  strong := stopping_density

theorem kernelProperties : SourceHeatKernelProperties.Properties normalized kernel :=
  ⟨measurable_kernel,nonnegative_kernel,symmetric_kernel,integral_one,fun s hs t ht ↦ chapman_kolmogorov s t hs ht⟩

end BCCK.GasketSourceHeatData
