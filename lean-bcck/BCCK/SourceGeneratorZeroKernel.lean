module
public import BCCK.HeatL2Decay
public import BCCK.SourceHeatKernelProperties
public import BCCK.SemigroupGeneratorDerivative

/-! # The original heat decay excludes a generator zero mode -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceGeneratorZeroKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "T" => SourceSemigroupKernelSymmetry.extend s.operator

include k hu in
/-- The original semigroup has the all-vector strong decay of its actual heat kernel. -/
theorem strong_decay (hr : 0 < r) (f : Lp ℝ 2 μ) :
    Tendsto (fun t : ℝ ↦ T t f) atTop (𝓝 0) := by
  have h := HeatL2Decay.tendsto_zero μ p k.measurable k.nonneg k.mass k.symmetric r C hu
    k.chapman hr f
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [HeatL2Decay.evolution_of_pos μ p k.measurable k.nonneg k.mass k.symmetric r C hu ht]
  apply Lp.ext
  have h₁ := HeatL2Operator.atTime_ae μ p k.measurable k.nonneg k.mass k.symmetric r C hu t ht f
  have h₂ := s.kernel t.toNNReal (Real.toNNReal_pos.mpr ht) f
  rw [Real.coe_toNNReal t ht.le] at h₂
  exact h₁.trans h₂.symm

include k hu in
/-- A state in the original unbounded generator's graph with derivative zero is zero. -/
theorem eq_zero_of_graph (hr : 0 < r) (f : Lp ℝ 2 μ) (hf : (f,0) ∈ s.generator.graph) :
    f = 0 := by
  have hd := (s.graph f 0).mpr hf
  have he : ∀ t : ℝ, 0 ≤ t → T t f = f := by
    intro t ht
    have hi := SemigroupGeneratorDerivative.integral_orbit T
      (SourceSemigroupKernelSymmetry.extend_comp s.operator s.comp)
      (SourceSemigroupKernelSymmetry.continuous_extend s.operator s.continuous) hd t ht
    simp only [map_zero,intervalIntegral.integral_zero,SourceSemigroupKernelSymmetry.extend,
      Real.toNNReal_zero,s.zero,ContinuousLinearMap.id_apply] at hi
    exact sub_eq_zero.mp hi.symm
  have hl := strong_decay μ p k r C hu s hr f
  have hconst : Tendsto (fun _ : ℝ ↦ f) atTop (𝓝 0) := by
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using he t ht
  exact tendsto_nhds_unique tendsto_const_nhds hconst

end BCCK.SourceGeneratorZeroKernel
