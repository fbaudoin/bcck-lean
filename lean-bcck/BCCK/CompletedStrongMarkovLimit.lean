module

public import BCCK.CompletedStrongMarkovTest
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual original strong Markov tests at completed bounded stopping times

Raw finite-grid stopping times and their original SMP identities are proved
before the continuous-path limit. The fixed-positive-time transition observable
is required continuous here; the source heat kernel discharges it separately.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedStrongMarkovLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Original transition averages retain every actual bounded-observable bound. -/
theorem norm_average_le (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (B : ℝ≥0 → Ω → X) (u : ℝ≥0) (f : X → ℝ) (C : ℝ)
    (hC : ∀ y, ‖f y‖ ≤ C) (y : X) : ‖∫ η, f (B u η) ∂P y‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P y) (Eventually.of_forall (fun η ↦ hC (B u η)))

/-- Actual original SMP passes through the raw finite grids to every completed bounded stop.
The conclusion is the literal completed stopped-event integral identity at fixed u>0. -/
theorem integrable_and_setIntegral (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (u : ℝ≥0) (hu : 0 < u)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (hg : Continuous (fun y ↦ ∫ η, f (B u η) ∂P y))
    (A : Set (NullMeasurableSpace Ω (P x))) (hA : MeasurableSet[hτ.measurableSpace] A) :
    Integrable (fun ω : NullMeasurableSpace Ω (P x) ↦
      f (B (τ (PAM.ProbabilityCompletion.forget (P x) ω) + u)
        (PAM.ProbabilityCompletion.forget (P x) ω))) (P x).completion ∧
    Integrable (fun ω : NullMeasurableSpace Ω (P x) ↦
      ∫ η, f (B u η) ∂P (B (τ (PAM.ProbabilityCompletion.forget (P x) ω))
        (PAM.ProbabilityCompletion.forget (P x) ω))) (P x).completion ∧
    (∫ ω in A, f (B (τ (PAM.ProbabilityCompletion.forget (P x) ω) + u)
      (PAM.ProbabilityCompletion.forget (P x) ω)) ∂(P x).completion) =
    ∫ ω in A, (∫ η, f (B u η) ∂P (B (τ (PAM.ProbabilityCompletion.forget (P x) ω))
      (PAM.ProbabilityCompletion.forget (P x) ω))) ∂(P x).completion := by
  let δ : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hδ : ∀ n, 0 < δ n := by intro n; dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ, hs, hbσ, hfσ, hlim⟩ :=
    FiniteGridStopping.exists_original_sequence (P x) ℱ τ hτ T hT δ hδ hδlim
  let Ωc := NullMeasurableSpace Ω (P x)
  let forget := PAM.ProbabilityCompletion.forget (P x)
  let F : ℕ → Ωc → ℝ := fun n ω ↦ f (B (σ n (forget ω) + u) (forget ω))
  let G : ℕ → Ωc → ℝ := fun n ω ↦ ∫ η, f (B u η) ∂P (B (σ n (forget ω)) (forget ω))
  have hFG : ∀ n,
      (∫ ω in A, F n ω ∂(P x).completion) = ∫ ω in A, G n ω ∂(P x).completion := by
    intro n
    exact CompletedStrongMarkovTest.original_smp P ℱ B hsmp x (σ n) (hs n) (hfσ n) τ hτ
      (hlim.mono (fun _ h ↦ (h.1 n).1)) u hu f hf.measurable ⟨C, hC, hb⟩ A hA
  have hFi : ∀ n, Integrable (F n) (P x).completion := by
    intro n
    have hi := (hsmp x (σ n) (hs n) u hu f hf.measurable ⟨C, hC, hb⟩).1
    exact (PAM.ProbabilityCompletion.integrable_iff (P x) hi.aestronglyMeasurable).mpr hi
  have hGi : ∀ n, Integrable (G n) (P x).completion := by
    intro n
    have he := (hsmp x (σ n) (hs n) u hu f hf.measurable ⟨C, hC, hb⟩).2
    have hi : Integrable (fun ω ↦ ∫ η, f (B u η) ∂P (B (σ n ω) ω)) (P x) :=
      integrable_condExp.congr he
    exact (PAM.ProbabilityCompletion.integrable_iff (P x) hi.aestronglyMeasurable).mpr hi
  have hall : ∀ᵐ ω : Ωc ∂(P x).completion,
      Continuous (fun t : ℝ≥0 ↦ B t (forget ω)) ∧
      Tendsto (fun n ↦ σ n (forget ω)) atTop (𝓝 (τ (forget ω))) := by
    change ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω) ∧
      Tendsto (fun n ↦ σ n ω) atTop (𝓝 (τ ω))
    exact hc.and (hlim.mono (fun _ h ↦ h.2))
  have hFlim : ∀ᵐ ω : Ωc ∂(P x).completion,
      Tendsto (fun n ↦ F n ω) atTop (𝓝 (f (B (τ (forget ω) + u) (forget ω)))) := by
    filter_upwards [hall] with ω hω
    exact hf.continuousAt.tendsto.comp
      (hω.1.continuousAt.tendsto.comp (hω.2.add_const u))
  have hGlim : ∀ᵐ ω : Ωc ∂(P x).completion,
      Tendsto (fun n ↦ G n ω) atTop
        (𝓝 (∫ η, f (B u η) ∂P (B (τ (forget ω)) (forget ω)))) := by
    filter_upwards [hall] with ω hω
    exact hg.continuousAt.tendsto.comp (hω.1.continuousAt.tendsto.comp hω.2)
  have hFm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hFi n).aestronglyMeasurable) hFlim
  have hGm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hGi n).aestronglyMeasurable) hGlim
  refine ⟨Integrable.of_bound hFm C (Eventually.of_forall (fun ω ↦ hb _)),
    Integrable.of_bound hGm C
      (Eventually.of_forall (fun ω ↦ norm_average_le P B u f C hb _)), ?_⟩
  have hFl := tendsto_integral_of_dominated_convergence (μ := (P x).completion.restrict A)
    (fun _ ↦ C) (fun n ↦ (hFi n).aestronglyMeasurable.restrict) (integrable_const C)
    (fun n ↦ Eventually.of_forall (fun ω ↦ hb _)) (ae_restrict_of_ae hFlim)
  have hGl := tendsto_integral_of_dominated_convergence (μ := (P x).completion.restrict A)
    (fun _ ↦ C) (fun n ↦ (hGi n).aestronglyMeasurable.restrict) (integrable_const C)
    (fun n ↦ Eventually.of_forall (fun ω ↦ norm_average_le P B u f C hb _))
    (ae_restrict_of_ae hGlim)
  exact tendsto_nhds_unique hFl (hGl.congr' (Eventually.of_forall (fun n ↦ (hFG n).symm)))

end BCCK.CompletedStrongMarkovLimit
