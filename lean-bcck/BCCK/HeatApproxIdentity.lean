module
public import BCCK.HeatTailDilation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The actual heat approximate identity at a continuity point

Unit row mass, nonnegative heat values and the previously proved genuine
spatial tails imply pointwise convergence of the original kernel integral.
Global boundedness and continuity at the chosen point suffice; uniform
continuity and a supplied strong-continuity assertion are not used.
The original measure may be infinite. L² strong continuity is a further step.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace BCCK.HeatApproxIdentity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

include hmass
omit [MetricSpace X] [OpensMeasurableSpace X] in
/-- A bounded measurable input is genuinely integrable against every positive-time heat row. -/
theorem integrable_row_mul (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    (M : ℝ) (hb : ∀ y, |f y| ≤ M) (t : ℝ) (ht : 0 < t) (x : X) :
    Integrable (fun y => p t x y * f y) μ :=
  (HeatTailDilation.row_integrable p μ hmass t ht x).mul_bdd hf
    (ae_of_all μ fun y => by simpa [Real.norm_eq_abs] using hb y)

include hn
/-- Local continuity control and the genuine spatial tail bound the actual integral error. -/
theorem error_le (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    (M : ℝ) (hb : ∀ y, |f y| ≤ M) (x : X) (R ε t : ℝ)
    (hε : 0 ≤ ε) (ht : 0 < t)
    (hloc : ∀ y ∈ Metric.ball x R, |f y - f x| ≤ ε) :
    |(∫ y, p t x y * f y ∂μ) - f x| ≤ ε + 2 * M * HeatTailDilation.tail p μ t x R := by
  have hi := HeatTailDilation.row_integrable p μ hmass t ht x
  have hfi := integrable_row_mul μ p hmass f hf M hb t ht x
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hb x)
  have hdiff : ∀ y, |f y - f x| ≤ 2 * M := fun y => by
    calc
      |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hb y) (hb x)
      _ = 2 * M := by ring
  have hdi : Integrable (fun y => p t x y * (f y - f x)) μ :=
    hi.mul_bdd (hf.sub aestronglyMeasurable_const)
      (ae_of_all μ fun y => by simpa [Real.norm_eq_abs] using hdiff y)
  have heq : (∫ y, p t x y * (f y - f x) ∂μ) =
      (∫ y, p t x y * f y ∂μ) - f x := by
    simp_rw [mul_sub]
    rw [integral_sub hfi (hi.mul_const (f x)), integral_mul_const, hmass t ht x, one_mul]
  let s := (Metric.ball x R)ᶜ
  have hs : MeasurableSet s := measurableSet_ball.compl
  have hbound : ∀ y, ‖p t x y * (f y - f x)‖ ≤
      ε * p t x y + 2 * M * s.indicator (p t x) y := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn t ht x y)]
    by_cases hy : y ∈ Metric.ball x R
    · have hsy : y ∉ s := by simpa [s] using hy
      rw [indicator_of_notMem hsy, mul_zero, add_zero, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hloc y hy) (hn t ht x y)
    · have hsy : y ∈ s := hy
      rw [indicator_of_mem hsy]
      calc
        _ ≤ p t x y * (2 * M) := mul_le_mul_of_nonneg_left (hdiff y) (hn t ht x y)
        _ ≤ ε * p t x y + 2 * M * p t x y := by
          have hh := mul_nonneg hε (hn t ht x y)
          nlinarith
  calc
    _ = ‖∫ y, p t x y * (f y - f x) ∂μ‖ := by rw [heq, Real.norm_eq_abs]
    _ ≤ ∫ y, ‖p t x y * (f y - f x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ε * p t x y + 2 * M * s.indicator (p t x) y ∂μ :=
      integral_mono_ae hdi.norm ((hi.const_mul ε).add ((hi.indicator hs).const_mul (2 * M)))
        (ae_of_all μ hbound)
    _ = _ := by
      rw [integral_add (hi.const_mul ε) ((hi.indicator hs).const_mul (2 * M)),
        integral_const_mul, integral_const_mul, hmass t ht x, mul_one, integral_indicator hs]
      rfl
/-- Actual spatial concentration and continuity at one point imply heat convergence there. -/
theorem tendsto_at (htail : ∀ R > 0, ∀ x,
    Tendsto (fun t => HeatTailDilation.tail p μ t x R) (𝓝[>] 0) (𝓝 0))
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (M : ℝ) (hb : ∀ y, |f y| ≤ M)
    (x : X) (hcont : ContinuousAt f x) :
    Tendsto (fun t => ∫ y, p t x y * f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R, hR, hlocal⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  have hhlim := (htail R hR x).const_mul (2 * M)
  simp only [mul_zero] at hhlim
  have hsmall := hhlim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) hsmall
  rw [Real.dist_eq]
  have hl : ∀ y ∈ Metric.ball x R, |f y - f x| ≤ ε / 2 := by
    intro y hy
    exact (Real.dist_eq (f y) (f x) ▸ hlocal (by simpa [Metric.mem_ball, dist_comm] using hy)).le
  have hh := error_le μ p hn hmass f hf M hb x R (ε / 2) t (half_pos hε).le ht hl
  linarith

omit hn in
/-- Literal source sub-Gaussian estimates give the actual approximate identity, with no C0 premise. -/
theorem tendsto_of_subGaussian (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ t > 0, ∀ x y,
      c * t ^ (-r) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y,
      p t x y ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ) (M : ℝ) (hb : ∀ y, |f y| ≤ M)
    (x : X) (hcont : ContinuousAt f x) :
    Tendsto (fun t => ∫ y, p t x y * f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_at μ p (HeatTailDilation.heat_nonneg p r dw c C hc hlower) hmass
    (fun R hR x => HeatTailDilation.tail_tendsto_zero p r dw c C hdw hc hC hlower hupper μ hmass R hR x)
    f hf M hb x hcont

omit hn in
/-- In particular every actual bounded continuous real function has the source heat limit at every point. -/
theorem boundedContinuous_tendsto (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ t > 0, ∀ x y,
      c * t ^ (-r) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y,
      p t x y ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
    (f : BoundedContinuousFunction X ℝ) (x : X) :
    Tendsto (fun t => ∫ y, p t x y * f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_of_subGaussian μ p hmass r dw c C hdw hc hC hlower hupper f
    f.continuous.aestronglyMeasurable ‖f‖
    (fun y => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
    x f.continuous.continuousAt

end BCCK.HeatApproxIdentity
