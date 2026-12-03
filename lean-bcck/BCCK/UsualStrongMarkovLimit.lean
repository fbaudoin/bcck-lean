module
public import BCCK.RightFiltrationStopping
public import BCCK.CompletedStrongMarkovLimit

/-! # Exact Markov tests after completion and right-continuous augmentation -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal
noncomputable section

namespace BCCK.UsualStrongMarkovLimit

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [mΩ : MeasurableSpace Ω]

/-- The original filtration augmented by all ambient null sets, then made right continuous. -/
def usual (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
  (CompletedBallExitTime.filtration P ℱ).rightCont

instance usual_complete (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) :
    (usual P ℱ).IsComplete P.completion :=
  RightFiltrationStopping.rightCont_isComplete _ _

instance usual_rightContinuous (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) :
    (usual P ℱ).IsRightContinuous :=
  inferInstanceAs ((CompletedBallExitTime.filtration P ℱ).rightCont.IsRightContinuous)

variable (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ a ∂P x, Continuous (fun t : ℝ≥0 ↦ B t a))

local notation "Ωc" => NullMeasurableSpace Ω (P x)
local notation "forget" => PAM.ProbabilityCompletion.forget (P x)
local notation "ℱc" => CompletedBallExitTime.filtration (P x) ℱ

include hsmp hc in
/-- Every everywhere-finite stop in the usual augmentation satisfies the exact
stopped-event Markov test for bounded continuous observables. -/
theorem setIntegral (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (usual (P x) ℱ)
      (fun a : Ωc ↦ (τ (forget a) : WithTop ℝ≥0)))
    (u : ℝ≥0) (hu : 0 < u) (f : X → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (hg : Continuous (fun y ↦ ∫ a, f (B u a) ∂P y))
    (A : Set Ωc) (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ a in A, f (B (τ (forget a)+u) (forget a)) ∂(P x).completion) =
    ∫ a in A, (∫ b, f (B u b) ∂P (B (τ (forget a)) (forget a))) ∂(P x).completion := by
  let δ (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let τn (n : ℕ) (a : Ω) : ℝ≥0 := min (τ a) (n:ℝ≥0)
  let σ (n : ℕ) (a : Ω) : ℝ≥0 := τn n a+δ n
  let An (n : ℕ) : Set Ωc := A ∩ {a | τ (forget a) ≤ (n:ℝ≥0)}
  have hτn (n : ℕ) : IsStoppingTime (usual (P x) ℱ)
      (fun a : Ωc ↦ (τn n (forget a) : WithTop ℝ≥0)) := by
    simpa only [τn, WithTop.coe_min] using hτ.min_const (n:ℝ≥0)
  have hσ (n : ℕ) : IsStoppingTime (ℱc)
      (fun a : Ωc ↦ (σ n (forget a) : WithTop ℝ≥0)) :=
    RightFiltrationStopping.shift (ℱc) _ (hτn n) (hδ n)
  have hAn (n : ℕ) : MeasurableSet[(hτn n).measurableSpace] (An n) := by
    have h := hτ.measurableSet_inter_le
      (isStoppingTime_const (usual (P x) ℱ) (n:ℝ≥0)) A hA
    simpa only [An, τn, WithTop.coe_min, WithTop.coe_le_coe] using h
  have hAnσ (n : ℕ) : MeasurableSet[(hσ n).measurableSpace] (An n) :=
    RightFiltrationStopping.stopped_past_le_shift (ℱc) _ (hτn n) (hδ n) _ (hAn n)
  let H (y : X) : ℝ := ∫ a, f (B u a) ∂P y
  let F (n : ℕ) (a : Ωc) : ℝ := f (B (σ n (forget a)+u) (forget a))
  let G (n : ℕ) (a : Ωc) : ℝ := H (B (σ n (forget a)) (forget a))
  have hh (n : ℕ) := CompletedStrongMarkovLimit.integrable_and_setIntegral
    P ℱ B hsmp x hc (σ n) (hσ n) ((n:ℝ≥0)+δ n)
    (fun a ↦ add_le_add (min_le_right (τ a) (n:ℝ≥0)) le_rfl) u hu f hf C hC hb hg (An n) (hAnσ n)
  have hAraw : MeasurableSet A := hτ.measurableSpace_le _ hA
  have hAnraw (n : ℕ) : MeasurableSet (An n) := (hσ n).measurableSpace_le _ (hAnσ n)
  have he (n : ℕ) :
      (∫ a, (An n).indicator (F n) a ∂(P x).completion) =
        ∫ a, (An n).indicator (G n) a ∂(P x).completion := by
    rw [integral_indicator (hAnraw n), integral_indicator (hAnraw n)]
    exact (hh n).2.2
  let F₀ (a : Ωc) := f (B (τ (forget a)+u) (forget a))
  let G₀ (a : Ωc) := H (B (τ (forget a)) (forget a))
  have hcl : ∀ᵐ a : Ωc ∂(P x).completion, Continuous (fun t : ℝ≥0 ↦ B t (forget a)) := hc
  have hev (a : Ωc) : ∀ᶠ n : ℕ in atTop, τ (forget a) ≤ (n:ℝ≥0) := by
    obtain ⟨N,hN⟩ := exists_nat_ge (τ (forget a))
    exact eventually_atTop.mpr ⟨N,fun n hn ↦ hN.trans (Nat.cast_le.mpr hn)⟩
  have hs (a : Ωc) : Tendsto (fun n ↦ σ n (forget a)) atTop (𝓝 (τ (forget a))) := by
    have h : Tendsto (fun n ↦ τ (forget a)+δ n) atTop (𝓝 (τ (forget a))) := by
      simpa only [add_zero] using tendsto_const_nhds.add hδlim
    exact h.congr' ((hev a).mono (fun _ hle ↦ by simp only [σ, τn, min_eq_left hle]))
  have hl (a : Ωc) (L : ℕ → Ωc → ℝ) (l : ℝ)
      (hL : Tendsto (fun n ↦ L n a) atTop (𝓝 l)) :
      Tendsto (fun n ↦ (An n).indicator (L n) a) atTop
        (𝓝 (A.indicator (fun _ ↦ l) a)) := by
    by_cases ha : a ∈ A
    · rw [indicator_of_mem ha]
      apply hL.congr'
      filter_upwards [hev a] with n hn
      exact (indicator_of_mem (show a ∈ An n from ⟨ha,hn⟩) _).symm
    · rw [indicator_of_notMem ha]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall (fun n ↦
        (indicator_of_notMem (fun h : a ∈ An n ↦ ha h.1) _).symm)
  have hF := tendsto_integral_of_dominated_convergence (μ := (P x).completion)
    (fun _ ↦ C) (fun n ↦ (hh n).1.aestronglyMeasurable.indicator (hAnraw n)) (integrable_const C)
    (fun n ↦ Eventually.of_forall (fun a ↦ by
      by_cases h : a ∈ An n
      · rw [indicator_of_mem h]; exact hb _
      · rw [indicator_of_notMem h, norm_zero]; exact hC))
    (hcl.mono (fun a ha ↦ hl a F (F₀ a)
      (hf.continuousAt.tendsto.comp (ha.continuousAt.tendsto.comp ((hs a).add_const u)))))
  have hG := tendsto_integral_of_dominated_convergence (μ := (P x).completion)
    (fun _ ↦ C) (fun n ↦ (hh n).2.1.aestronglyMeasurable.indicator (hAnraw n)) (integrable_const C)
    (fun n ↦ Eventually.of_forall (fun a ↦ by
      by_cases h : a ∈ An n
      · rw [indicator_of_mem h]
        exact CompletedStrongMarkovLimit.norm_average_le P B u f C hb _
      · rw [indicator_of_notMem h, norm_zero]; exact hC))
    (hcl.mono (fun a ha ↦ hl a G (G₀ a)
      (hg.continuousAt.tendsto.comp (ha.continuousAt.tendsto.comp (hs a)))))
  rw [← integral_indicator hAraw, ← integral_indicator hAraw]
  exact tendsto_nhds_unique hF (hG.congr' (Eventually.of_forall (fun n ↦ (he n).symm)))

end BCCK.UsualStrongMarkovLimit
