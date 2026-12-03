module

public import BCCK.StoppedRemainingTime
public import BCCK.BallExitHorizon

/-! # Actual original pre-horizon ball-exit contribution

The bounded stop is CONSTRUCTED from the actual original closed hit. Its
stopping property and random remaining-time identity are proved earlier. The
literal original transition density replaces the random future law on the
strict exit event, with genuine restricted integrability on both sides.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitContribution
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- The actual original exit contributes the literal heat-density integral at t−(exit∧t).
No exit-stopping, remaining-time Markov or Hunt conclusion is supplied as a premise. -/
theorem test_identity (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x z : X) (R : ℝ)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω)) (t : ℝ≥0)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ) :
    let forget := PAM.ProbabilityCompletion.forget (P x)
    let σ := ContinuousBallExitTime.bounded B z R t
    let E := {ω : NullMeasurableSpace Ω (P x) |
      ContinuousBallExitTime.firstHit B z R (forget ω) < (t : WithTop ℝ≥0)}
    IntegrableOn (fun ω ↦ f (B t (forget ω))) E (P x).completion ∧
    IntegrableOn (fun ω ↦ ∫ v,
      p ((t - σ (forget ω) : ℝ≥0) : ℝ) (B (σ (forget ω)) (forget ω)) v * f v ∂μ)
      E (P x).completion ∧
      (∫ ω in E, f (B t (forget ω)) ∂(P x).completion) =
        ∫ ω in E, (∫ v,
          p ((t - σ (forget ω) : ℝ≥0) : ℝ) (B (σ (forget ω)) (forget ω)) v * f v ∂μ)
          ∂(P x).completion := by
  let Ωc := NullMeasurableSpace Ω (P x)
  let forget := PAM.ProbabilityCompletion.forget (P x)
  let σ := ContinuousBallExitTime.bounded B z R t
  let E : Set Ωc := {ω | ContinuousBallExitTime.firstHit B z R (forget ω) < (t : WithTop ℝ≥0)}
  have hσ := CompletedBallExitTime.isStoppingTime_bounded (P x) B ℱ hadapt z z R t hc
  have hm := StoppedRemainingTime.test_identity P ℱ B hsmp x hc σ hσ t
    (ContinuousBallExitTime.bounded_le B z R t) t f hf C hC hb μ p
    (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hp hn hlaw
  have he : {ω : Ωc | σ (forget ω) < t} = E := by
    ext ω
    exact BallExitHorizon.bounded_lt_iff B z R t (forget ω)
  dsimp only at hm
  rw [he] at hm
  have hfirst := CompletedBallExitTime.isStoppingTime (P x) B ℱ hadapt z z R hc
  have hE : MeasurableSet E :=
    (CompletedBallExitTime.filtration (P x) ℱ).le t E (hfirst.measurableSet_lt t)
  have hG : (fun ω : Ωc ↦ ∫ η, f (B (t - σ (forget ω)) η)
      ∂P (B (σ (forget ω)) (forget ω))) =ᵐ[(P x).completion.restrict E]
      (fun ω ↦ ∫ v, p ((t - σ (forget ω) : ℝ≥0) : ℝ) (B (σ (forget ω)) (forget ω)) v * f v ∂μ) := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    have ht : σ (forget ω) < t := (BallExitHorizon.bounded_lt_iff B z R t (forget ω)).mpr hω
    have hu : 0 < t - σ (forget ω) := tsub_pos_iff_lt.mpr ht
    have hK : Continuous (fun a : X × X ↦ p ((t - σ (forget ω) : ℝ≥0) : ℝ) a.1 a.2) := by
      simpa only [PositiveTimeHeat.zeroExtend_of_pos p
        (show 0 < ((t - σ (forget ω) : ℝ≥0) : ℝ) from hu)] using
          PositiveTimeHeat.continuous_slice p hp ((t - σ (forget ω) : ℝ≥0) : ℝ) hu
    exact HeatTransitionExpectation.expectation μ (P (B (σ (forget ω)) (forget ω)))
      (B (t - σ (forget ω))) ((hadapt _).mono (ℱ.le _) le_rfl) (p ((t - σ (forget ω) : ℝ≥0) : ℝ))
      hK.measurable (hn _ hu) _ (hlaw _ hu _) f hf.measurable
  exact ⟨hm.1, hm.2.1.congr hG, hm.2.2.trans (integral_congr_ae hG)⟩

end BCCK.BallExitContribution
