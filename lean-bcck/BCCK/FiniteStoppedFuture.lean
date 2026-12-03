module

public import BCCK.CompletedStrongMarkovConditional

/-! # Actual finite stopped-past choices of positive future time

Finite parameter cells belong to the actual completed stopping past. The
fixed-time original SMP test identities are summed over those cells; no random
remaining-time Markov formula is supplied as a premise.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.FiniteStoppedFuture

private theorem finite_eval {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (r : Ω → ι) (hr : ∀ i, MeasurableSet[m] {ω | r ω = i})
    (F G : ι → Ω → ℝ) (hF : ∀ i, Integrable (F i) μ) (hG : ∀ i, Integrable (G i) μ)
    (he : ∀ i A, MeasurableSet[m] A → (∫ ω in A, F i ω ∂μ) = ∫ ω in A, G i ω ∂μ) :
    Integrable (fun ω ↦ F (r ω) ω) μ ∧ Integrable (fun ω ↦ G (r ω) ω) μ ∧
      ∀ A, MeasurableSet[m] A →
        (∫ ω in A, F (r ω) ω ∂μ) = ∫ ω in A, G (r ω) ω ∂μ := by
  have hsum (H : ι → Ω → ℝ) :
      (fun ω ↦ H (r ω) ω) = (fun ω ↦ ∑ i : ι, {ω | r ω = i}.indicator (H i) ω) := by
    funext ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    simp
  have hFi : ∀ i, Integrable ({ω | r ω = i}.indicator (F i)) μ :=
    fun i ↦ (hF i).indicator (hm _ (hr i))
  have hGi : ∀ i, Integrable ({ω | r ω = i}.indicator (G i)) μ :=
    fun i ↦ (hG i).indicator (hm _ (hr i))
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum F]
    exact integrable_finsetSum _ (fun i _ ↦ hFi i)
  · rw [hsum G]
    exact integrable_finsetSum _ (fun i _ ↦ hGi i)
  · intro A hA
    rw [hsum F, hsum G, integral_finsetSum _ (fun i _ ↦ (hFi i).integrableOn),
      integral_finsetSum _ (fun i _ ↦ (hGi i).integrableOn)]
    apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_indicator (hm _ (hr i)), setIntegral_indicator (hm _ (hr i))]
    exact he i (A ∩ {ω | r ω = i}) (hA.inter (hr i))

variable {X Ω ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω] [Fintype ι]

/-- The original fixed-time SMP DERIVES the actual finite random-future test identity. -/
theorem original_smp (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (u : ι → ℝ≥0) (hu : ∀ i, 0 < u i)
    (r : NullMeasurableSpace Ω (P x) → ι)
    (hr : ∀ i, MeasurableSet[hτ.measurableSpace] {ω | r ω = i})
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (hg : ∀ i, Continuous (fun y ↦ ∫ η, f (B (u i) η) ∂P y)) :
    let forget := PAM.ProbabilityCompletion.forget (P x)
    let F := fun ω ↦ f (B (τ (forget ω) + u (r ω)) (forget ω))
    let G := fun ω ↦ ∫ η, f (B (u (r ω)) η) ∂P (B (τ (forget ω)) (forget ω))
    Integrable F (P x).completion ∧ Integrable G (P x).completion ∧
      ∀ A, MeasurableSet[hτ.measurableSpace] A →
        (∫ ω in A, F ω ∂(P x).completion) = ∫ ω in A, G ω ∂(P x).completion := by
  dsimp only
  refine finite_eval (P x).completion hτ.measurableSpace hτ.measurableSpace_le r hr
    (fun i ω ↦ f (B (τ (PAM.ProbabilityCompletion.forget (P x) ω) + u i)
      (PAM.ProbabilityCompletion.forget (P x) ω)))
    (fun i ω ↦ ∫ η, f (B (u i) η) ∂P (B (τ (PAM.ProbabilityCompletion.forget (P x) ω))
      (PAM.ProbabilityCompletion.forget (P x) ω))) ?_ ?_ ?_
  · intro i
    exact (CompletedStrongMarkovLimit.integrable_and_setIntegral P ℱ B hsmp x hc τ hτ
      T hT (u i) (hu i) f hf C hC hb (hg i) univ MeasurableSet.univ).1
  · intro i
    exact (CompletedStrongMarkovLimit.integrable_and_setIntegral P ℱ B hsmp x hc τ hτ
      T hT (u i) (hu i) f hf C hC hb (hg i) univ MeasurableSet.univ).2.1
  · intro i A hA
    exact (CompletedStrongMarkovLimit.integrable_and_setIntegral P ℱ B hsmp x hc τ hτ
      T hT (u i) (hu i) f hf C hC hb (hg i) A hA).2.2

end BCCK.FiniteStoppedFuture
