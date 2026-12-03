module

public import BCCK.HeatInitialProfile
public import BCCK.HeatStrongFeller
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local L² truncations preserve the literal bounded heat averages -/

@[expose] public section
open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.HeatBoundedApproximation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (g : X → ℝ) (B : ℝ)

def cutoff (n : ℕ) : X → ℝ := (Metric.ball o (n+1:ℝ)).indicator g

theorem measurable_cutoff (hg : Measurable g) (n : ℕ) : Measurable (cutoff o g n) :=
  hg.indicator measurableSet_ball

omit [MeasurableSpace X] [BorelSpace X] in
theorem norm_cutoff_le (hB : 0 ≤ B) (hgB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) (x : X) :
    ‖cutoff o g n x‖ ≤ B := by
  unfold cutoff
  by_cases h : x ∈ Metric.ball o (n+1:ℝ)
  · rw [indicator_of_mem h]
    exact hgB x
  · rw [indicator_of_notMem h,norm_zero]
    exact hB

/-- The literal truncations are in the actual original L² and keep the same cap. -/
theorem memLp_cutoff (hfin : ∀ R > 0, μ (Metric.ball o R) < ∞) (hg : Measurable g)
    (hgB : ∀ x, ‖g x‖ ≤ B) (n : ℕ) : MemLp (cutoff o g n) 2 μ := by
  let : IsFiniteMeasure (μ.restrict (Metric.ball o (n+1:ℝ))) :=
    isFiniteMeasure_restrict.mpr (hfin _ (by positivity)).ne
  apply (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
  exact MemLp.of_bound hg.aestronglyMeasurable.restrict B (ae_of_all _ hgB)

variable (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)

include k in
/-- The actual heat averages of the original L² truncations tend pointwise
to the original bounded heat average at every positive time and point. -/
theorem tendsto_average (hB : 0 ≤ B) (hg : Measurable g) (hgB : ∀ x, ‖g x‖ ≤ B)
    (t : ℝ) (ht : 0 < t) (x : X) :
    Tendsto (fun n ↦ ∫ y, p t x y * cutoff o g n y ∂μ) atTop
      (𝓝 (∫ y, p t x y * g y ∂μ)) := by
  have hp : Measurable (p t x) :=
    k.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hi : Integrable (p t x) μ :=
    HeatStrongFeller.integrable_rows μ (fun (z : X) ↦ p t z) (k.mass t ht) x
  apply tendsto_integral_of_dominated_convergence (fun z ↦ p t x z * B)
  · intro n
    exact (hp.mul (measurable_cutoff o g hg n)).aestronglyMeasurable
  · exact hi.mul_const B
  · intro n
    apply ae_of_all
    intro z
    rw [norm_mul,Real.norm_of_nonneg (k.nonneg t ht x z)]
    exact mul_le_mul_of_nonneg_left (norm_cutoff_le o g B hB hgB n z) (k.nonneg t ht x z)
  · apply ae_of_all
    intro z
    apply tendsto_const_nhds.congr'
    obtain ⟨n,hn⟩ := exists_nat_gt (dist z o)
    filter_upwards [eventually_ge_atTop n] with m hm
    have hz : z ∈ Metric.ball o (m+1:ℝ) := by
      apply Metric.mem_ball.mpr
      have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [cutoff,indicator_of_mem hz]

end BCCK.HeatBoundedApproximation
