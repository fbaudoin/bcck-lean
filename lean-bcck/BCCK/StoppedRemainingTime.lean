module

public import BCCK.PositiveRemainingTime
public import BCCK.StoppedRandomFuture

/-! # Literal original pre-horizon remaining-time identity

The actual random-future limit is instantiated with t−σ on {σ<t} and positive
fallback1 elsewhere. The final original observables use t and t−σ literally;
zero-time density and nullity of the horizon event are never assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.StoppedRemainingTime
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- Actual original heat/SMP data give the literal t−σ identity on the true stopped event {σ<t}. -/
theorem test_identity (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω)) (σ : Ω → ℝ≥0)
    (hσ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (σ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, σ ω ≤ T) (t : ℝ≥0)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (μ : Measure X) (p : ℝ → X → X → ℝ) (hB : ∀ s, Measurable (B s))
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ s > 0, ∀ y z, 0 ≤ p s y z)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ z in A, p s y z ∂μ) :
    let forget := PAM.ProbabilityCompletion.forget (P x)
    let E := {ω : NullMeasurableSpace Ω (P x) | σ (forget ω) < t}
    IntegrableOn (fun ω ↦ f (B t (forget ω))) E (P x).completion ∧
    IntegrableOn (fun ω ↦ ∫ η, f (B (t - σ (forget ω)) η) ∂P (B (σ (forget ω)) (forget ω)))
      E (P x).completion ∧
      (∫ ω in E, f (B t (forget ω)) ∂(P x).completion) =
        ∫ ω in E, (∫ η, f (B (t - σ (forget ω)) η) ∂P (B (σ (forget ω)) (forget ω)))
          ∂(P x).completion := by
  let Ωc := NullMeasurableSpace Ω (P x)
  let forget := PAM.ProbabilityCompletion.forget (P x)
  let S : Ωc → ℝ≥0 := fun ω ↦ σ (forget ω)
  let E : Set Ωc := {ω | S ω < t}
  have hSm : Measurable[hσ.measurableSpace] S :=
    StrongMarkovStateProperty.measurable_finite_stopping
      (CompletedBallExitTime.filtration (P x) ℱ) S hσ
  have hE : MeasurableSet[hσ.measurableSpace] E := measurableSet_lt hSm measurable_const
  have hEa : MeasurableSet E := hσ.measurableSpace_le E hE
  have hm := StoppedRandomFuture.source_integrable_and_setIntegral P ℱ B hsmp x hc σ hσ T hT
    (PositiveRemainingTime.remaining S t)
    (@PositiveRemainingTime.measurable Ωc hσ.measurableSpace S hSm t)
    (max t 1) (PositiveRemainingTime.bounded S t) (PositiveRemainingTime.pos S t)
    f hf C hC hb μ p hB hp hn hlaw E hE
  have hF : (fun ω : Ωc ↦ f (B (S ω + PositiveRemainingTime.remaining S t ω) (forget ω)))
      =ᵐ[(P x).completion.restrict E] (fun ω ↦ f (B t (forget ω))) := by
    filter_upwards [ae_restrict_mem hEa] with ω hω
    rw [PositiveRemainingTime.add_eq S t ω hω]
  have hG : (fun ω : Ωc ↦ ∫ η, f (B (PositiveRemainingTime.remaining S t ω) η)
      ∂P (B (S ω) (forget ω))) =ᵐ[(P x).completion.restrict E]
        (fun ω ↦ ∫ η, f (B (t - S ω) η) ∂P (B (S ω) (forget ω))) := by
    filter_upwards [ae_restrict_mem hEa] with ω hω
    simp only [PositiveRemainingTime.remaining, ite_eq_left (show S ω < t from hω)]
  refine ⟨hm.1.integrableOn.congr hF, hm.2.1.integrableOn.congr hG, ?_⟩
  exact (integral_congr_ae hF).symm.trans (hm.2.2.trans (integral_congr_ae hG))

end BCCK.StoppedRemainingTime
