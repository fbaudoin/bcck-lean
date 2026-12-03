module
public import BCCK.SourceHeatKernelProperties
public import BCCK.HeatGeneratorMaximality
public import BCCK.SymmetricResolventOperator

/-! # The original semigroup and unbounded generator of a continuous heat family -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.HeatSemigroupDataOfKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p k.measurable k.nonneg k.mass k.symmetric r C hu)

local notation "P" => HeatL2Decay.evolution μ p k.measurable k.nonneg k.mass k.symmetric r C hu
local notation "R" => HeatLaplaceResolvent.operator μ p k.measurable k.nonneg k.mass k.symmetric r C hu hc
local notation "hi" => HeatLaplaceResolvent.injective_operator μ p k.measurable k.nonneg
  k.mass k.symmetric r C hu k.chapman hc
local notation "hsym" => HeatLaplaceResolvent.inner_operator μ p k.measurable k.nonneg
  k.mass k.symmetric r C hu hc
local notation "A" => SymmetricResolventOperator.operator R hi

/-- The same operator realizes the heat-kernel semigroup and has a
self-adjoint generator whose full graph is the right derivative graph. -/
def semigroup : SourceHeatKernelProperties.SemigroupData μ p where
  operator := fun t ↦ P t
  comp t s := by
    simpa only [NNReal.coe_add] using HeatL2Decay.evolution_comp μ p
      k.measurable k.nonneg k.mass k.symmetric r C hu k.chapman t s t.coe_nonneg s.coe_nonneg
  zero := HeatL2Decay.evolution_zero μ p k.measurable k.nonneg k.mass k.symmetric r C hu
  continuous := hc
  generator := A
  selfadjoint := SymmetricResolventOperator.isSelfAdjoint_operator R hi hsym
  graph f a := by
    have he : (fun t : ℝ ↦ SourceSemigroupKernelSymmetry.extend (fun s : ℝ≥0 ↦ P s) t f) =
        (fun t : ℝ ↦ P t f) := by
      funext t
      exact congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ L f)
        (HeatLaplaceResolvent.evolution_toNNReal μ p k.measurable k.nonneg k.mass k.symmetric r C hu t)
    rw [he, SymmetricResolventOperator.mem_graph_iff]
    have hg := HeatGeneratorMaximality.mem_graph_iff μ p
      k.measurable k.nonneg k.mass k.symmetric r C hu k.chapman hc (f,a)
    rw [HeatGeneratorMaximality.operator_eq_rangeOperator,
      HeatResolventGenerator.mem_graph_iff] at hg
    exact hg.symm
  kernel t ht f := by
    rw [HeatL2Decay.evolution_of_pos μ p k.measurable k.nonneg k.mass k.symmetric r C hu
      (NNReal.coe_pos.mpr ht)]
    exact HeatL2Operator.atTime_ae μ p k.measurable k.nonneg k.mass k.symmetric r C hu t
      (NNReal.coe_pos.mpr ht) f

end BCCK.HeatSemigroupDataOfKernel
