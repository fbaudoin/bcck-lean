module
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
/-!
# Shrinking-ball averages recover genuine continuous density values

Finite positive ball masses make the normalized restriction a probability.
A genuine local norm bound therefore bounds its average. Continuity at the
original point and radii tending to zero yield the pointwise average limit.
No almost-everywhere differentiation theorem or doubling hypothesis is used.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.ShrinkingBallAverage
variable {X : Type*} [MeasurableSpace X]

/-- Actual finite nonzero normalization preserves the local norm bound. -/
theorem norm_average_sub_le (ν : Measure X) [IsFiniteMeasure ν] [NeZero ν]
    (f : X → ℝ) (hfi : Integrable f ν) (c ε : ℝ)
    (hb : ∀ᵐ x ∂ν, ‖f x-c‖ ≤ ε) : ‖(⨍ x, f x ∂ν)-c‖ ≤ ε := by
  have hb' : ∀ᵐ x ∂((ν univ)⁻¹ • ν), ‖f x-c‖ ≤ ε :=
    hb.filter_mono (Measure.ae_mono' Measure.smul_absolutelyContinuous)
  have hh : ‖⨍ x, f x-c ∂ν‖ ≤ ε := by
    simpa only [average,probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (ν univ)⁻¹ • ν) hb')
  have he : (⨍ x, f x-c ∂ν) = (⨍ x, f x ∂ν)-c := by
    simpa only [Pi.sub_apply,average_const] using average_sub hfi (integrable_const c)
  rwa [he] at hh

variable [MetricSpace X] [OpensMeasurableSpace X]

/-- Every integrable shrinking-ball average converges to the actual continuous value. -/
theorem tendsto (μ : Measure X) (f : X → ℝ) (x : X) (hc : ContinuousAt f x)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hpos : ∀ n, μ (Metric.ball x (ρ n)) ≠ 0)
    (hfinite : ∀ n, μ (Metric.ball x (ρ n)) < ∞)
    (hi : ∀ n, IntegrableOn f (Metric.ball x (ρ n)) μ) :
    Tendsto (fun n ↦ ⨍ y in Metric.ball x (ρ n), f y ∂μ) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hlocal⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  have hsmall := (tendsto_order.1 hρ).2 δ hδ
  filter_upwards [hsmall] with n hn
  let ν := μ.restrict (Metric.ball x (ρ n))
  let : IsFiniteMeasure ν := ⟨by simpa only [ν,Measure.restrict_apply_univ] using hfinite n⟩
  let : NeZero ν := ⟨fun h ↦ hpos n (Measure.restrict_eq_zero.mp h)⟩
  have hb : ∀ᵐ y ∂ν, ‖f y-f x‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [← dist_eq_norm]
    exact (hlocal ((show dist y x < ρ n from hy).trans hn)).le
  rw [dist_eq_norm]
  exact (norm_average_sub_le ν f (hi n) (f x) (ε/2) hb).trans_lt (half_lt_self hε)
end BCCK.ShrinkingBallAverage
