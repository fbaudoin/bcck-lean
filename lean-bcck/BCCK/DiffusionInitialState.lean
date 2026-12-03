module

public import BCCK.DiffusionTailBound
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The original diffusion actually starts at its stated starting point

Positive-time heat tails imply concentration at the original starting point.
An actual a.e. continuous path has the same positive-time subsequence limit
at time zero; no initial-state condition is supplied as a premise.
-/

@[expose] public section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace BCCK.DiffusionInitialState

/-- Fixed strictly positive original process times decreasing to zero. -/
def step (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

/-- Every chosen process time is positive. -/
theorem step_pos (n : ℕ) : 0 < step n := by dsimp [step]; positivity

/-- These are genuine original nonnegative times converging to zero. -/
theorem tendsto_step : Tendsto step atTop (𝓝 (0 : ℝ≥0)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Their real-valued versions approach zero through strictly positive times. -/
theorem tendsto_coe_step : Tendsto (fun n ↦ (step n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
  have h0 : Tendsto (fun n ↦ (step n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp tendsto_step
  exact tendsto_nhdsWithin_iff.mpr ⟨h0, Eventually.of_forall (fun n ↦ step_pos n)⟩

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Ω] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y,
    c * t ^ (-r) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y,
    p t x y ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

include hdw hc hC hlower hupper in
/-- Actual original positive-time states converge in measure to their stated starting point. -/
theorem tendstoInMeasure_state (z : X) :
    TendstoInMeasure (d.law z) (fun n ω ↦ d.path (step n) ω) atTop (fun _ ↦ z) := by
  have := d.probability z
  have hmass : ∀ s > 0, ∀ x, ∫ y, p s x y ∂μ = 1 := by
    intro s hs x
    have := d.probability x
    have hm := HeatTransitionExpectation.row_mass μ (d.law x) (d.path s.toNNReal)
      (p (s.toNNReal : ℝ)) x (d.density s.toNNReal (Real.toNNReal_pos.mpr hs) x)
    simpa only [Real.coe_toNNReal s hs.le] using hm
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro R hR
  have he := (HeatTailDilation.envelope_tendsto_zero
    (HeatTailDilation.prefactor r (1 / (dw - 1)) c C) c R dw hc hR hdw).comp tendsto_coe_step
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ DiffusionTailBound.bound μ p d r dw c C hdw hc hC hlower hupper hmass
      (step n) (step_pos n) z R hR) he

include hdw hc hC hlower hupper in
/-- Source a.e. continuous paths force the SAME original process to start at z almost surely. -/
theorem startsAt_ae (z : X)
    (hcont : ∀ᵐ ω ∂d.law z, Continuous (fun t : ℝ≥0 ↦ d.path t ω)) :
    ∀ᵐ ω ∂d.law z, d.path 0 ω = z := by
  have hconc := tendstoInMeasure_state μ p d r dw c C hdw hc hC hlower hupper z
  obtain ⟨σ, hσ, hlim⟩ := hconc.exists_seq_tendsto_ae
  filter_upwards [hcont, hlim] with ω hω hωlim
  have hzero : Tendsto (fun n ↦ d.path (step (σ n)) ω) atTop (𝓝 (d.path 0 ω)) :=
    (hω.continuousAt.tendsto.comp tendsto_step).comp hσ.tendsto_atTop
  exact tendsto_nhds_unique hzero hωlim

include hdw hc hC hlower hupper in
/-- The actual original time-zero law is exactly the Dirac mass at its starting point. -/
theorem law_zero (z : X)
    (hcont : ∀ᵐ ω ∂d.law z, Continuous (fun t : ℝ≥0 ↦ d.path t ω)) :
    (d.law z).map (d.path 0) = Measure.dirac z := by
  have := d.probability z
  calc
    _ = (d.law z).map (fun _ ↦ z) := Measure.map_congr
      (startsAt_ae μ p d r dw c C hdw hc hC hlower hupper z hcont)
    _ = _ := by simp

end BCCK.DiffusionInitialState
