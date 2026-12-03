module
public import BCCK.ShrinkingBallAverage
public import Mathlib.Probability.Kernel.Basic
/-!
# Starting-point measurability of genuine continuous kernel densities

Each density value is recovered from literal transition masses of shrinking
balls. The actual measurable kernel gives measurable normalized masses, so the
pointwise limit is measurable. Joint density or path-law-family measurability
is not supplied as a hypothesis.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

namespace BCCK.ContinuousKernelDensity
open ProbabilityTheory
variable {A X : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Actual continuous density evaluation is measurable in the kernel parameter. -/
theorem measurable_evaluation (μ : Measure X) (κ : Kernel A X) (f : A → X → ℝ)
    (hi : ∀ a, Integrable (f a) μ) (hn : ∀ a x, 0 ≤ f a x)
    (hid : ∀ a, κ a = μ.withDensity (fun x ↦ ENNReal.ofReal (f a x)))
    (x : X) (hc : ∀ a, ContinuousAt (f a) x)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hpos : ∀ n, μ (Metric.ball x (ρ n)) ≠ 0)
    (hfinite : ∀ n, μ (Metric.ball x (ρ n)) < ∞) : Measurable (fun a ↦ f a x) := by
  have hmass (a : A) (n : ℕ) : (κ a).real (Metric.ball x (ρ n)) =
      ∫ y in Metric.ball x (ρ n), f a y ∂μ := by
    rw [hid a,withDensity_real_apply _ measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal (hi a).integrableOn (Eventually.of_forall (hn a)),
      ENNReal.toReal_ofReal (integral_nonneg (hn a))]
  have havg (a : A) (n : ℕ) : (⨍ y in Metric.ball x (ρ n), f a y ∂μ) =
      (κ a).real (Metric.ball x (ρ n)) / μ.real (Metric.ball x (ρ n)) := by
    rw [average_eq,smul_eq_mul,← hmass a n]
    simp only [measureReal_def,Measure.restrict_apply_univ,div_eq_inv_mul]
  apply measurable_of_tendsto_metrizable (f := fun n a ↦
    (κ a).real (Metric.ball x (ρ n)) / μ.real (Metric.ball x (ρ n)))
  · intro n
    exact (κ.measurable_coe measurableSet_ball).ennreal_toReal.div_const _
  · apply tendsto_pi_nhds.mpr
    intro a
    have ht := ShrinkingBallAverage.tendsto μ (f a) x (hc a) ρ hρ hpos hfinite
      (fun n ↦ (hi a).integrableOn)
    simpa only [havg a] using ht
end BCCK.ContinuousKernelDensity
