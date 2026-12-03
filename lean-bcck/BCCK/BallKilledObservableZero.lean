module

public import BCCK.BallKilledLaw
public import BCCK.BallSurvivalPathLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Order.WithTop

/-! # The actual killed-law observable limit at zero

AE continuous original paths and the actual AE initial state give convergence of
every bounded continuous terminal expectation to its ball-indicator value. The
proof uses the genuine original-law completion and dominated convergence. It
handles interior, exterior and boundary starting points without a boundary-null
premise or raw completeness. No L² strong-continuity theorem is asserted here.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BallKilledObservableZero
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
  (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun t : ℝ≥0 ↦ B t ω))
  (x : X) (hx : ∀ᵐ ω ∂Q, B 0 ω = x) (z : X) (R : ℝ)
  (f : X →ᵇ ℝ)

def sample (t : ℝ≥0) (ω : NullMeasurableSpace Ω Q) : ℝ :=
  (BallKilledLaw.survives Q B z R t).indicator
    (fun ω ↦ f (B t (PAM.ProbabilityCompletion.forget Q ω))) ω

include hadapt hc in
theorem measurable_sample (t : ℝ≥0) : Measurable (sample Q B z R f t) :=
  (f.continuous.measurable.comp (BallKilledLaw.measurable_horizon Q ℱ B hadapt t)).indicator
    (BallKilledLaw.measurable_survives Q ℱ B hadapt z R t hc)

omit [MeasurableSpace X] [BorelSpace X] in
theorem norm_sample (t : ℝ≥0) (ω : NullMeasurableSpace Ω Q) :
    ‖sample Q B z R f t ω‖ ≤ ‖f‖ := by
  by_cases hω : ω ∈ BallKilledLaw.survives Q B z R t
  · rw [sample, Set.indicator_of_mem hω]
    exact f.norm_coe_le_norm _
  · rw [sample, Set.indicator_of_notMem hω, norm_zero]
    exact norm_nonneg _

include hc hx in
omit [MeasurableSpace X] [BorelSpace X] in
theorem ae_tendsto_sample : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
    Tendsto (fun t : ℝ≥0 ↦ sample Q B z R f t ω) (𝓝 0)
      (𝓝 ((Metric.ball z R).indicator (f : X → ℝ) x)) := by
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun t ↦ B t (PAM.ProbabilityCompletion.forget Q ω)) ∧
      B 0 (PAM.ProbabilityCompletion.forget Q ω) = x := by
    change ∀ᵐ ω ∂Q, Continuous (fun t : ℝ≥0 ↦ B t ω) ∧ B 0 ω = x
    exact hc.and hx
  filter_upwards [hgood] with ω hω
  by_cases hxB : x ∈ Metric.ball z R
  · rw [Set.indicator_of_mem hxB]
    have hp : (0 : WithTop ℝ≥0) <
        ContinuousBallExitTime.firstHit B z R (PAM.ProbabilityCompletion.forget Q ω) :=
      ContinuousBallExitTime.firstHit_pos B z R _ hω.1
        (by simpa only [hω.2, Metric.mem_ball] using hxB)
    have hsoon : ∀ᶠ t : ℝ≥0 in 𝓝 0,
        (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R
          (PAM.ProbabilityCompletion.forget Q ω) := by
      have he := (WithTop.continuous_coe : Continuous ((↑) : ℝ≥0 → WithTop ℝ≥0)).tendsto 0
      exact he.eventually_lt_const (by simpa only [WithTop.coe_zero] using hp)
    have hcurve : Tendsto (fun t : ℝ≥0 ↦ f (B t (PAM.ProbabilityCompletion.forget Q ω)))
        (𝓝 0) (𝓝 (f x)) := by
      simpa only [Function.comp_def, hω.2] using (f.continuous.comp hω.1).tendsto (0 : ℝ≥0)
    apply hcurve.congr'
    filter_upwards [hsoon] with t ht
    exact (Set.indicator_of_mem (s := BallKilledLaw.survives Q B z R t)
      (a := ω) ht (fun η ↦ f (B t (PAM.ProbabilityCompletion.forget Q η)))).symm
  · rw [Set.indicator_of_notMem hxB]
    have hzero : ContinuousBallExitTime.firstHit B z R
        (PAM.ProbabilityCompletion.forget Q ω) ≤ (0 : WithTop ℝ≥0) := by
      have he := (ContinuousBallExitTime.firstHit_le_iff B z R
        (PAM.ProbabilityCompletion.forget Q ω) 0 hω.1).mpr
          ⟨0, le_rfl, by simpa only [hω.2, Metric.mem_ball] using not_lt.mp hxB⟩
      simpa only [WithTop.coe_zero] using he
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro t
    have ht : (t : WithTop ℝ≥0) ≥ ContinuousBallExitTime.firstHit B z R
        (PAM.ProbabilityCompletion.forget Q ω) :=
      hzero.trans (by exact_mod_cast (zero_le : 0 ≤ t))
    exact (Set.indicator_of_notMem (s := BallKilledLaw.survives Q B z R t)
      (a := ω) (not_lt.mpr ht) (fun η ↦ f (B t (PAM.ProbabilityCompletion.forget Q η)))).symm

variable [IsProbabilityMeasure Q]

include hadapt in
theorem integrable_law (t : ℝ≥0) : Integrable (f : X → ℝ) (BallKilledLaw.law Q B z R t) := by
  have hm := BallKilledLaw.mass_le_one Q ℱ B hadapt z R t
  have : IsFiniteMeasure (BallKilledLaw.law Q B z R t) := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  exact BoundedContinuousFunction.integrable (BallKilledLaw.law Q B z R t) f

include hadapt in
omit [BorelSpace X] in
theorem norm_integral_le (t : ℝ≥0) : ‖∫ y, f y ∂BallKilledLaw.law Q B z R t‖ ≤ ‖f‖ := by
  have hm := BallKilledLaw.mass_le_one Q ℱ B hadapt z R t
  have : IsFiniteMeasure (BallKilledLaw.law Q B z R t) := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have hreal : (BallKilledLaw.law Q B z R t).real univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hm
  calc
    _ ≤ ‖f‖ * (BallKilledLaw.law Q B z R t).real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)
    _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hreal (norm_nonneg _)
    _ = _ := mul_one _

include hadapt hc hx in
theorem tendsto_integral :
    Tendsto (fun t : ℝ≥0 ↦ ∫ y, f y ∂BallKilledLaw.law Q B z R t) (𝓝 0)
      (𝓝 ((Metric.ball z R).indicator (f : X → ℝ) x)) := by
  have he (t : ℝ≥0) : (∫ y, f y ∂BallKilledLaw.law Q B z R t) =
      ∫ ω : NullMeasurableSpace Ω Q, sample Q B z R f t ω ∂Q.completion := by
    rw [BallKilledLaw.integral_law Q ℱ B hadapt z R t f f.continuous.measurable,
      ← integral_indicator (BallKilledLaw.measurable_survives Q ℱ B hadapt z R t hc)]
    rfl
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := Q.completion) (F := sample Q B z R f)
    (f := fun _ ↦ (Metric.ball z R).indicator (f : X → ℝ) x) (fun _ ↦ ‖f‖)
    (Eventually.of_forall (fun t ↦
      (measurable_sample Q ℱ B hadapt hc z R f t).aestronglyMeasurable))
    (Eventually.of_forall (fun t ↦ Eventually.of_forall (norm_sample Q B z R f t)))
    (integrable_const _) (ae_tendsto_sample Q B hc x hx z R f)
  have hfun : (fun t : ℝ≥0 ↦ ∫ y, f y ∂BallKilledLaw.law Q B z R t) =
      fun t ↦ ∫ ω : NullMeasurableSpace Ω Q, sample Q B z R f t ω ∂Q.completion := funext he
  rw [hfun]
  simpa only [integral_const, probReal_univ, one_smul] using ht

end BCCK.BallKilledObservableZero
