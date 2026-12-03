module
public import BCCK.GasketHuntStopping
public import BCCK.GasketSourceHeatData

/-! # Association of the literal canonical gasket path kernels with the original regular form -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHuntAssociation
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert
open GasketMeasurablePathKernel GasketCanonicalStrongMarkov GasketTransitionLawIntegration
open GasketCanonicalGenerator GasketSourceHeatData

local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "hd" => GasketRegularDirichletForm.dense_inclusion
local notation "T" => GasketCanonicalSemigroup.operator

/-- The original continuous-coordinate process gives the actual associated
operator on normalized L², and its full derivative graph is the original weak form. -/
theorem associated :
    (∀ t : ℝ≥0, 0 < t → ∀ f : H,
      (T t f : Space → ℝ) =ᵐ[normalized] (fun x ↦ ∫ a, f (state t a) ∂law x)) ∧
    (∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
      ClosedFormAssociation.WeakGraph j f a) := by
  constructor
  · intro t ht f
    apply (semigroupData.kernel t ht f).trans
    have F : Measurable (f : Space → ℝ) := (Lp.stronglyMeasurable f).measurable
    exact Eventually.of_forall (fun x ↦
      ((GasketCanonicalUsualMarkov.integral_state t x f F).trans
        (GasketTransitionContinuity.integral_row t ht x f)).symm)
  · exact GasketCanonicalSemigroup.semigroup.associated

/-- All positive-time evaluations of original L² data are the continuous
representatives furnished by the actual closed-form lift. -/
theorem pointwise_representation (t : ℝ≥0) (ht : 0 < t) (f : H) (x : Space) :
    (∫ a, f (state t a) ∂law x) =
      GasketHeatEvaluation.evaluation x
        (GasketHeatKernel.lift GasketCanonicalSemigroup.semigroup t ht f) := by
  rw [GasketCanonicalUsualMarkov.integral_state t x f (Lp.stronglyMeasurable f).measurable,
    GasketTransitionContinuity.integral_row t ht x f]
  exact GasketHeatPointEvaluation.integral_eq_evaluation GasketCanonicalSemigroup.semigroup t ht x f

theorem continuous_representation (t : ℝ≥0) (ht : 0 < t) (f : H) :
    Continuous (fun x ↦ ∫ a, f (state t a) ∂law x) := by
  simp_rw [pointwise_representation t ht f]
  exact GasketHeatEvaluation.continuous_evaluation.clm_apply continuous_const

theorem intrinsic_continuous_representation (t : ℝ≥0) (ht : 0 < t) (f : H) :
    @Continuous Space ℝ GasketIntrinsicMetric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance (fun x ↦ ∫ a, f (state t a) ∂law x) := by
  rw [GasketIntrinsicBorel.topology_eq]
  exact continuous_representation t ht f

/-- The original conservative process stochastically preserves the constant one, including time zero. -/
theorem preserves_one (x : Space) (t : ℝ≥0) :
    (∫ a : C(ℝ≥0,Space), (fun _ : Space ↦ (1:ℝ)) (state t a) ∂law x) = 1 := by
  simp

end BCCK.GasketHuntAssociation
