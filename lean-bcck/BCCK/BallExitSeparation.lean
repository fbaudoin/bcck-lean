module
public import BCCK.BallExitKernel

/-! # Actual original exit-boundary separation

The bounded stop is the actual original first hit truncated at the horizon.
Original a.e. continuous paths and inside start give its boundary location on
the true pre-exit event, without an all-path assumption or a boundary-null claim.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitSeparation
variable {X : Type*} [MetricSpace X]

/-- The actual boundary state is separated from every interior test point by its geometric gap. -/
theorem gap (u v z : X) (R : ℝ) (hb : dist u z = R) :
    R - dist v z ≤ dist u v := by
  have h := dist_triangle u v z
  linarith

/-- One fixed positive local gap separates every nearby test point from the boundary. -/
theorem local_gap (u v v₀ z : X) (R : ℝ) (hb : dist u z = R)
    (hv : dist v v₀ < (R - dist v₀ z) / 2) :
    (R - dist v₀ z) / 2 ≤ dist u v := by
  have h := gap u v z R hb
  have h' := dist_triangle v v₀ z
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The true pre-horizon exit event gives a genuinely positive remaining time. -/
theorem residual_pos (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0)
    (ω : NullMeasurableSpace Ω Q) (hω : ω ∈ BallExitKernel.before Q B z R t) :
    0 < BallExitKernel.residual Q B z R t ω :=
  tsub_pos_iff_lt.mpr ((BallExitHorizon.bounded_lt_iff B z R t _).mpr hω)

variable [MeasurableSpace X] [BorelSpace X]

/-- Original a.e. path facts locate the actual bounded exit on the boundary under the same law. -/
theorem boundary_before (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)
    (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hstart : ∀ᵐ ω ∂Q, dist (B 0 ω) z < R) :
    ∀ᵐ ω ∂Q.completion.restrict (BallExitKernel.before Q B z R t),
      dist (BallExitKernel.state Q B z R t ω) z = R := by
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω Q ∂Q.completion,
      Continuous (fun s : ℝ≥0 ↦ B s (PAM.ProbabilityCompletion.forget Q ω)) ∧
      dist (B 0 (PAM.ProbabilityCompletion.forget Q ω)) z < R := by
    change ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω) ∧ dist (B 0 ω) z < R
    exact hc.and hstart
  filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hE] with ω hg he
  have hh := (BallExitHorizon.coe_bounded_eq_first B z R t
    (PAM.ProbabilityCompletion.forget Q ω) he).symm
  exact BallExitHorizon.boundary B z R
    (ContinuousBallExitTime.bounded B z R t (PAM.ProbabilityCompletion.forget Q ω))
    (PAM.ProbabilityCompletion.forget Q ω) hg.1 hg.2 hh

end BCCK.BallExitSeparation
