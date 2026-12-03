module

public import BCCK.BallSurvivalMarkovLimit
public import BCCK.CompletedStrongMarkovTest

/-! # True future survival transport against genuinely completed original past events

The actual original deterministic-future path identity is first proved on raw
past events. The existing finite-range stopped-past transport then extends it
to the true original-law completion. No raw completeness or completed path SMP
is presumed; both original observables are genuinely integrable before transfer.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedBallSurvivalTransport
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

include hB hp hn hlaw hadapt hsmp hc hh in
/-- Actual source state SMP DERIVES strict future survival transport on the TRUE completed past. -/
theorem setIntegral (x : X) (T : ℝ≥0) (A : Set (NullMeasurableSpace Ω (P x)))
    (hA : MeasurableSet[CompletedBallExitTime.filtration (P x) ℱ T] A) :
    (∫ ω in A, BallSurvivalIntegralLimit.target B z R ρ h T
      (PAM.ProbabilityCompletion.forget (P x) ω) ∂(P x).completion) =
      ∫ ω in A, BallSurvivalMarkovLimit.targetAverage P B z R ρ h
        (B T (PAM.ProbabilityCompletion.forget (P x) ω)) ∂(P x).completion := by
  let f : Ω → ℝ := BallSurvivalIntegralLimit.target B z R ρ h T
  let g : Ω → ℝ := fun ω ↦ BallSurvivalMarkovLimit.targetAverage P B z R ρ h (B T ω)
  have hwhole := BallSurvivalMarkovLimit.integral_product
    μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh hc x T (fun _ ↦ 1)
    measurable_const 1 zero_le_one (fun _ ↦ by simp)
  have hf : Integrable f (P x) := by simpa only [one_mul] using hwhole.1
  have hg : Integrable g (P x) := by simpa only [one_mul] using hwhole.2.1
  have hσ := isStoppingTime_const ℱ T
  have hτ := isStoppingTime_const (CompletedBallExitTime.filtration (P x) ℱ) T
  have he : ∀ D : Set Ω, MeasurableSet[hσ.measurableSpace] D →
      (∫ ω in D, f ω ∂P x) = ∫ ω in D, g ω ∂P x := by
    intro D hD
    have hDT : MeasurableSet[ℱ T] D :=
      hσ.measurableSpace_le_of_le_const (fun _ ↦ le_rfl) D hD
    have hDm : MeasurableSet D := ℱ.le T D hDT
    let w : Ω → ℝ := D.indicator (fun _ ↦ 1)
    have hw : Measurable[ℱ T] w := measurable_const.indicator hDT
    have hb : ∀ ω, ‖w ω‖ ≤ 1 := by
      intro ω
      by_cases hω : ω ∈ D <;> simp [w, hω]
    have hhI := (BallSurvivalMarkovLimit.integral_product
      μ p P B hB hp hn hlaw ℱ hadapt hsmp z R ρ h hh hc x T w hw 1 zero_le_one hb).2.2
    have hprod (F : Ω → ℝ) : (fun ω ↦ w ω * F ω) = D.indicator F := by
      funext ω
      by_cases hω : ω ∈ D <;> simp [w, hω]
    change (∫ ω, w ω * f ω ∂P x) = ∫ ω, w ω * g ω ∂P x at hhI
    rw [hprod f, hprod g, integral_indicator hDm, integral_indicator hDm] at hhI
    exact hhI
  have hAf : MeasurableSet[hτ.measurableSpace] A :=
    hτ.le_measurableSpace_of_const_le (fun _ ↦ le_rfl) A hA
  exact CompletedStrongMarkovTest.setIntegral_transport (P x) ℱ (fun _ ↦ T) hσ
    (Set.finite_singleton T |>.subset (by intro u hu; obtain ⟨ω, rfl⟩ := hu; rfl)) (fun _ ↦ T) hτ
    (Eventually.of_forall (fun _ ↦ le_rfl)) f g hf hg he A hAf

end BCCK.CompletedBallSurvivalTransport
