module

public import BCCK.GasketSourceDirichletForm
public import BCCK.GasketIntrinsicBorel
public import BCCK.EuclideanSourceDirichletForm

/-! # Essential-support locality and the original intrinsic gasket topology -/

@[expose] public section
open MeasureTheory Set Filter
open scoped BCCK.GasketDilationSpace InnerProductSpace
noncomputable section

namespace BCCK.SourceDirichletFormLocality

open SourceDirichletFormContract

/-- Local almost-everywhere constancy means constancy of a Borel version
on the actual open neighborhood. -/
theorem const_rep_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (u : Lp ℝ 2 μ)
    (U : Set X) (hU : IsOpen U) (c : ℝ) :
    (∀ᵐ x ∂μ, x ∈ U → u x = c) ↔
      ∃ f : X → ℝ, Measurable f ∧ (u : X → ℝ) =ᵐ[μ] f ∧ EqOn f (fun _ ↦ c) U := by
  classical
  constructor
  · intro hu
    let f := U.piecewise (fun _ ↦ c) (u : X → ℝ)
    refine ⟨f, measurable_const.piecewise hU.measurableSet (Lp.stronglyMeasurable u).measurable,
      ?_, fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx⟩
    filter_upwards [hu] with x hx
    by_cases h : x ∈ U
    · rw [show f x = c from piecewise_eq_of_mem _ _ _ h]
      exact hx h
    · exact (piecewise_eq_of_notMem _ _ _ h).symm
  · rintro ⟨f, _, huf, hf⟩
    filter_upwards [huf] with x hx hxU
    exact hx.trans (hf hxU)

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- FOT E.6 follows from E.7 using the complement of one essential support. -/
theorem local_of_strong [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
    (μ : Measure X) (j : V →L[ℝ] Lp ℝ 2 μ) (h : StronglyLocal μ j) (u v : V)
    (hu : IsCompact (support μ (j u))) (hv : IsCompact (support μ (j v)))
    (huv : Disjoint (support μ (j u)) (support μ (j v))) :
    ClosedFormAssociation.energy j u v = 0 := by
  have hU : IsOpen (support μ (j u))ᶜ := Measure.isOpen_compl_support
  have hsub : support μ (j v) ⊆ (support μ (j u))ᶜ := by
    intro x hxv hxu
    exact Set.disjoint_left.mp huv hxu hxv
  exact h u v hu hv (support μ (j u))ᶜ hU hsub 0 (ae_zero_off_support μ (j u))

open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert

local notation "I" => GasketIntrinsicMetric.metric
local notation "IT" => (@UniformSpace.toTopologicalSpace Space
  (@PseudoMetricSpace.toUniformSpace Space (@MetricSpace.toPseudoMetricSpace Space I)))

/-- The literal intrinsic metric gives the same regularity and locality
on the original normalized measure and unchanged spatial inclusion. -/
theorem intrinsic_form :
    @Regular Space Domain IT _ _ _ normalized inclusion ∧
      @StronglyLocal Space Domain IT _ _ _ normalized inclusion := by
  rw [GasketIntrinsicBorel.topology_eq]
  exact GasketSourceDirichletForm.form.2

end BCCK.SourceDirichletFormLocality
