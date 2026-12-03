module

public import BCCK.ContinuousBallExitTime

/-! # Actual ball-exit horizon and its non-negligible boundary event

Deterministic truncation preserves the strict pre-horizon exit event. A
continuous path starting inside reaches the actual ball boundary when its
first exit equals the horizon; no assertion that this event is null is used.
-/

@[expose] public section
open Set
open scoped NNReal Classical
noncomputable section
namespace BCCK.BallExitHorizon
variable {X Ω : Type*} [MetricSpace X] (B : ℝ≥0 → Ω → X)

/-- Actual finite truncation preserves precisely the strict original pre-horizon exit event. -/
theorem bounded_lt_iff (x : X) (R : ℝ) (t : ℝ≥0) (ω : Ω) :
    ContinuousBallExitTime.bounded B x R t ω < t ↔
      ContinuousBallExitTime.firstHit B x R ω < (t : WithTop ℝ≥0) := by
  rw [← WithTop.coe_lt_coe, ContinuousBallExitTime.coe_bounded, min_lt_iff]
  simp only [lt_self_iff_false, or_false]

/-- Before the horizon, the actual bounded stop is literally the original finite first hit. -/
theorem coe_bounded_eq_first (x : X) (R : ℝ) (t : ℝ≥0) (ω : Ω)
    (h : ContinuousBallExitTime.firstHit B x R ω < (t : WithTop ℝ≥0)) :
    (ContinuousBallExitTime.bounded B x R t ω : WithTop ℝ≥0) =
      ContinuousBallExitTime.firstHit B x R ω := by
  rw [ContinuousBallExitTime.coe_bounded, min_eq_left h.le]

/-- On the literal first-exit horizon event, the actual horizon state lies on the boundary. -/
theorem boundary (x : X) (R : ℝ) (t : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s : ℝ≥0 ↦ B s ω)) (hstart : dist (B 0 ω) x < R)
    (he : ContinuousBallExitTime.firstHit B x R ω = (t : WithTop ℝ≥0)) :
    dist (B t ω) x = R := by
  have hne : (ContinuousBallExitTime.hitSet B x R ω).Nonempty := by
    by_contra hn
    simp only [ContinuousBallExitTime.firstHit, ite_eq_right hn] at he
    exact WithTop.coe_ne_top he.symm
  have ht : sInf (ContinuousBallExitTime.hitSet B x R ω) = t := by
    simpa only [ContinuousBallExitTime.firstHit, ite_eq_left hne, WithTop.coe_inj] using he
  simpa only [ht] using ContinuousBallExitTime.first_boundary B x R ω hc hstart hne

/-- A test vanishing outside the OPEN ball has zero contribution on the actual exit-at-t event. -/
theorem test_zero_at_exit (x : X) (R : ℝ) (t : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s : ℝ≥0 ↦ B s ω)) (hstart : dist (B 0 ω) x < R)
    (he : ContinuousBallExitTime.firstHit B x R ω = (t : WithTop ℝ≥0))
    (f : X → ℝ) (hf : ∀ z, R ≤ dist z x → f z = 0) : f (B t ω) = 0 :=
  hf _ (boundary B x R t ω hc hstart he).ge

/-- Actual a.e. path and initial-state facts retain the original exit-at-t boundary event. -/
theorem boundary_ae [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (x : X) (R : ℝ) (t : ℝ≥0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hs : ∀ᵐ ω ∂P, dist (B 0 ω) x < R) :
    ∀ᵐ ω ∂P, ContinuousBallExitTime.firstHit B x R ω = (t : WithTop ℝ≥0) →
      dist (B t ω) x = R := by
  filter_upwards [hc, hs] with ω hω hsω
  exact boundary B x R t ω hω hsω

end BCCK.BallExitHorizon
