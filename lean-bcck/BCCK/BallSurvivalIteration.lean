module

public import BCCK.CompletedBallSurvivalTransport
public import BCCK.BallSurvivalEvents
public import BCCK.BallSurvivalProbability

/-! # Genuine original strict-survival iteration from an actual one-step return bound

The derived ORIGINAL path transport is applied on the true completed past event.
Actual continuous-time concatenation bounds the next event, giving a recurrence
and its iteration. The one-step input is the actual killed probability; the
source squared-core theorem supplies it without a target survival assumption.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallSurvivalIteration
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (z : X) (R ρ : ℝ) (h : ℝ≥0) (hh : 0 < h)

  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun u : ℝ≥0 ↦ B u ω))

  (b : ℝ) (hb : 0 ≤ b)
  (hreturn : ∀ y, dist y z < ρ → b ≤ (BallKilledLaw.law (P y) B z R h).real (Metric.ball z ρ))

include hB hp hn hlaw hadapt hsmp hc hh hreturn in
/-- The actual completed survival/return event obeys the proved original one-step recurrence. -/
theorem step (x : X) (T : ℝ≥0) :
    b * (P x).completion.real (BallSurvivalEvents.event (P x) B z R ρ T) ≤
      (P x).completion.real (BallSurvivalEvents.event (P x) B z R ρ (T + h)) := by
  let E := BallSurvivalEvents.event (P x) B z R ρ T
  let N := BallSurvivalEvents.event (P x) B z R ρ (T + h)
  have hET := BallSurvivalEvents.measurable_past (P x) ℱ B hadapt z R ρ T (hc x)
  have hNT := BallSurvivalEvents.measurable_past (P x) ℱ B hadapt z R ρ (T + h) (hc x)
  have hE : MeasurableSet E := (CompletedBallExitTime.filtration (P x) ℱ).le T E hET
  have hN : MeasurableSet N := (CompletedBallExitTime.filtration (P x) ℱ).le (T + h) N hNT
  let f := BallSurvivalIntegralLimit.target B z R ρ h T
  let g := fun ω : Ω ↦ BallSurvivalMarkovLimit.targetAverage P B z R ρ h (B T ω)
  have hwhole := BallSurvivalMarkovLimit.integral_product
    μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh hc x T (fun _ ↦ 1)
    measurable_const 1 zero_le_one (fun _ ↦ by simp)
  have hf : Integrable f (P x) := by simpa only [one_mul] using hwhole.1
  have hg : Integrable g (P x) := by simpa only [one_mul] using hwhole.2.1
  have hfC := (PAM.ProbabilityCompletion.integrable_iff (P x) hf.aestronglyMeasurable).mpr hf
  have hgC := (PAM.ProbabilityCompletion.integrable_iff (P x) hg.aestronglyMeasurable).mpr hg
  have hlower : ∀ᵐ ω ∂(P x).completion.restrict E,
      b ≤ g (PAM.ProbabilityCompletion.forget (P x) ω) := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    have hret := hreturn (B T (PAM.ProbabilityCompletion.forget (P x) ω)) hω.2
    have heq := BallSurvivalProbability.integral_target
      (P (B T (PAM.ProbabilityCompletion.forget (P x) ω))) ℱ B hadapt
      (hc (B T (PAM.ProbabilityCompletion.forget (P x) ω))) z R ρ h hh
    rw [← heq] at hret
    exact hret
  have hgood : ∀ᵐ ω : NullMeasurableSpace Ω (P x) ∂(P x).completion,
      Continuous (fun u ↦ B u (PAM.ProbabilityCompletion.forget (P x) ω)) := by
    change ∀ᵐ ω ∂P x, Continuous (fun u ↦ B u ω)
    exact hc x
  have hdom : ∀ᵐ ω ∂(P x).completion,
      E.indicator (fun ω ↦ f (PAM.ProbabilityCompletion.forget (P x) ω)) ω ≤
        N.indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hgood] with ω hω
    by_cases hωE : ω ∈ E
    · by_cases hfuture : (∀ u ≤ h, dist (B (T + u)
          (PAM.ProbabilityCompletion.forget (P x) ω)) z < R) ∧
          dist (B (T + h) (PAM.ProbabilityCompletion.forget (P x) ω)) z < ρ
      · have hbit : f (PAM.ProbabilityCompletion.forget (P x) ω) = 1 := by
          exact ite_eq_left hfuture
        have hcat := BallSurvivalEvents.concatenate B _ hω z R ρ T h hωE.1 hbit
        have hωN : ω ∈ N := ⟨hcat.1, hcat.2⟩
        simp only [Set.indicator_of_mem hωE, Set.indicator_of_mem hωN, hbit, le_refl]
      · have hbit : f (PAM.ProbabilityCompletion.forget (P x) ω) = 0 := by
          exact ite_eq_right hfuture
        simp only [Set.indicator_of_mem hωE, hbit]
        by_cases hωN : ω ∈ N <;> simp [hωN]
    · simp only [Set.indicator_of_notMem hωE]
      by_cases hωN : ω ∈ N <;> simp [hωN]
  calc
    _ = ∫ _ in E, b ∂(P x).completion := by
      rw [setIntegral_const]
      simp only [smul_eq_mul, mul_comm, E]
    _ ≤ ∫ ω in E, g (PAM.ProbabilityCompletion.forget (P x) ω) ∂(P x).completion :=
      integral_mono_ae (integrable_const _) hgC.integrableOn hlower
    _ = ∫ ω in E, f (PAM.ProbabilityCompletion.forget (P x) ω) ∂(P x).completion :=
      (CompletedBallSurvivalTransport.setIntegral μ p P B hB hp hn hlaw ℱ hadapt hsmp
        z R ρ h hh hc x T E hET).symm
    _ = ∫ ω, E.indicator (fun ω ↦ f (PAM.ProbabilityCompletion.forget (P x) ω)) ω
        ∂(P x).completion := (integral_indicator hE).symm
    _ ≤ ∫ ω, N.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P x).completion :=
      integral_mono_ae (hfC.indicator hE) ((integrable_const _).indicator hN) hdom
    _ = _ := by
      rw [integral_indicator_const _ hN]
      simp only [smul_eq_mul, mul_one, N]

include hB hp hn hlaw hadapt hsmp hc hh hb hreturn in
/-- Genuine n-step ORIGINAL survival AND core return; no discrete hitting or path-SMP premise. -/
theorem iterate (x : X) (hρR : ρ ≤ R)
    (hstart : ∀ᵐ ω ∂P x, dist (B 0 ω) z < ρ) (n : ℕ) :
    b ^ n ≤ (P x).completion.real (BallSurvivalEvents.event (P x) B z R ρ (n • h)) := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_nsmul]
    rw [BallSurvivalEvents.zero_real_mass (P x) B z R ρ hρR (hc x) hstart]
  | succ n ih =>
    calc
      _ = b * b ^ n := by rw [pow_succ]; ring
      _ ≤ b * (P x).completion.real (BallSurvivalEvents.event (P x) B z R ρ (n • h)) :=
        mul_le_mul_of_nonneg_left ih hb
      _ ≤ (P x).completion.real (BallSurvivalEvents.event (P x) B z R ρ (n • h + h)) :=
        step μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh hc b hreturn x (n • h)
      _ = _ := by rw [succ_nsmul]

end BCCK.BallSurvivalIteration
