module

public import BCCK.BallPathLawPartition
public import BCCK.SourceStrongMarkovData
public import BCCK.DiffusionInitialState

/-! # Genuine source open-ball Hunt measure identity

Actual original transition laws, random remaining-time SMP and nonnegative
Fubini identify the original pre-exit measure. The actual path-law partition
then gives the killed-law identity on the OPEN ball, retaining the horizon
boundary event until restriction. The final source adapter derives the actual
inside start from the original two-sided heat bounds and a.e. continuous paths.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallHunt
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x z : X) (R : ℝ) (t : ℝ≥0)
  (ht : 0 < t) (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
    (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ)

include hadapt hsmp ht hc hp hn hlaw in
/-- Actual killed law plus extended exit density equals the SAME original heat law on the ball. -/
theorem measure_identity (hstart : ∀ᵐ ω ∂P x, dist (B 0 ω) z < R) :
    (HeatL2Operator.rowMeasure μ (p t) x).restrict (Metric.ball z R) =
      BallKilledLaw.law (P x) B z R t +
        (BallExitKernel.measure μ (P x) p B z R t).restrict (Metric.ball z R) := by
  have hBt : Measurable (B t) := (hadapt t).mono (ℱ.le t) le_rfl
  have hmap : (P x).completion.map
      (fun ω ↦ B t (PAM.ProbabilityCompletion.forget (P x) ω)) =
        HeatL2Operator.rowMeasure μ (p t) x := by
    have hcomp := Measure.map_map (μ := (P x).completion) hBt
      (PAM.ProbabilityCompletion.measurable_forget (P x))
    rw [(PAM.ProbabilityCompletion.measurePreserving_forget (P x)).map_eq] at hcomp
    calc
      _ = (P x).map (B t) := by simpa only [Function.comp_def] using hcomp.symm
      _ = _ := HeatTransitionExpectation.law_eq μ (P x) (B t) hBt (p t) (hn t ht) x
        (hlaw t ht x)
  have hpart := BallPathLawPartition.restrict_ball (P x) ℱ B hadapt z R t hc hstart
  rw [hmap, ← BallExitKernelLaw.source_eq P ℱ B hadapt hsmp x z R t hc μ p hp hn hlaw] at hpart
  exact hpart

include hadapt hsmp ht hc hp hn hlaw in
/-- Original two-sided heat bounds DERIVE the inside-start foundation for the actual Hunt identity.
No killed law, Hunt identity, initial-state conclusion or boundary-null premise is supplied. -/
theorem source_measure_identity (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
    (hlower : ∀ s > 0, ∀ y v,
      c * s ^ (-r) * Real.exp (-(C * (dist y v ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s y v)
    (hupper : ∀ s > 0, ∀ y v,
      p s y v ≤ C * s ^ (-r) * Real.exp (-(c * (dist y v ^ dw / s) ^ (1 / (dw - 1)))))
    (hxin : dist x z < R) :
    (HeatL2Operator.rowMeasure μ (p t) x).restrict (Metric.ball z R) =
      BallKilledLaw.law (P x) B z R t +
        (BallExitKernel.measure μ (P x) p B z R t).restrict (Metric.ball z R) := by
  let d := SourceStrongMarkovData.transitionData μ p P ℱ B
    (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hlaw hsmp
  have h0 := DiffusionInitialState.startsAt_ae μ p d r dw c C hdw hcv hCv hlower hupper x hc
  have hstart : ∀ᵐ ω ∂P x, dist (B 0 ω) z < R := by
    change ∀ᵐ ω ∂P x, B 0 ω = x at h0
    filter_upwards [h0] with ω hω
    simpa only [hω] using hxin
  exact measure_identity P ℱ B hadapt hsmp x z R t ht hc μ p hp hn hlaw hstart

end BCCK.SourceBallHunt
