module

public import BCCK.BallExitRealError
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual interior endpoint continuity of the literal exit error

For a FIXED original starting law and horizon, boundary separation gives a
common integrable bound near every interior endpoint. The original positive
remaining time is positive a.e. on the exit event, so actual positive-time heat
continuity and dominated convergence prove continuity of the real exit integral.
No continuity in the starting point or canonical killed kernel is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitErrorContinuity
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) [IsProbabilityMeasure Q] (ℱ : Filtration ℝ≥0 mΩ)
  (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < R)
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hdw : 0 < dw) (hq : 0 < q)
  (hcv : 0 < c) (hCv : 0 < C)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ q)))

include hadapt hc hstart hp hn hr hdw hq hcv hCv hupper in
/-- The actual real exit integral is continuous at EVERY interior spatial endpoint. -/
theorem continuousAt (v₀ : X) (hv₀ : dist v₀ z < R) :
    ContinuousAt (fun v ↦ ∫ ω in BallExitKernel.before Q B z R t,
      BallExitRealError.value Q B z R t p v ω ∂Q.completion) v₀ := by
  let δ := (R - dist v₀ z) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hv₀)
  obtain ⟨K, hK, hbound⟩ :=
    SubGaussianOffDiagonalHeat.uniform_bound p r dw q c C hdw hq hcv hCv hupper hr
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  apply continuousAt_of_dominated (bound := fun _ ↦ K * δ ^ (-(dw * r)))
  · apply Eventually.of_forall
    intro v
    have hm : Measurable (fun ω : NullMeasurableSpace Ω Q ↦
        PositiveTimeHeat.zeroExtend p (BallExitKernel.residual Q B z R t ω)
          (BallExitKernel.state Q B z R t ω) v) :=
      (PositiveTimeHeat.measurable p hp).comp
        ((measurable_coe_nnreal_real.comp
          (BallExitKernel.measurable_residual Q ℱ B hadapt z R t hc)).prodMk
            ((BallExitKernel.measurable_state Q ℱ B hadapt z R t hc).prodMk measurable_const))
    exact hm.aestronglyMeasurable.restrict.congr
      (BallExitRealError.value_ae_eq Q ℱ B hadapt z R t hc p v)
  · filter_upwards [Metric.ball_mem_nhds v₀ hδ] with v hv
    filter_upwards [BallExitSeparation.boundary_before Q ℱ B hadapt z R t hc hstart,
      ae_restrict_mem hE] with ω hb he
    have hu := BallExitSeparation.residual_pos Q B z R t ω he
    rw [BallExitRealError.value, Real.norm_eq_abs,
      abs_of_nonneg (hn (BallExitKernel.residual Q B z R t ω) hu
        (BallExitKernel.state Q B z R t ω) v)]
    exact hbound δ hδ _ hu _ _ (BallExitSeparation.local_gap _ v v₀ z R hb hv)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hE] with ω he
    have hu := BallExitSeparation.residual_pos Q B z R t ω he
    have hh := (PositiveTimeHeat.continuous_slice p hp
      (BallExitKernel.residual Q B z R t ω) hu).comp
        ((show Continuous (fun _ : X ↦ BallExitKernel.state Q B z R t ω) from
          continuous_const).prodMk (continuous_id : Continuous (fun v : X ↦ v)))
    simpa only [Function.comp_def, id_eq, PositiveTimeHeat.zeroExtend,
      show 0 < (BallExitKernel.residual Q B z R t ω : ℝ) from hu, ite_eq_left,
      BallExitRealError.value] using hh.continuousAt (x := v₀)

include hadapt hc hstart hp hn hr hdw hq hcv hCv hupper in
/-- For a fixed original law/horizon the literal error is continuous throughout the open ball. -/
theorem continuousOn :
    ContinuousOn (fun v ↦ ∫ ω in BallExitKernel.before Q B z R t,
      BallExitRealError.value Q B z R t p v ω ∂Q.completion) (Metric.ball z R) := by
  intro v hv
  exact (continuousAt Q ℱ B hadapt z R t hc hstart p hp hn
    r dw q c C hr hdw hq hcv hCv hupper v hv).continuousWithinAt

end BCCK.BallExitErrorContinuity
