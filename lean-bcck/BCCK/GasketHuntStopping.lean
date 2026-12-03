module
public import BCCK.GasketHuntPathFacts
public import BCCK.UsualStrongMarkovFiniteEvent
public import BCCK.ContinuousStoppingClock

/-! # The canonical gasket process at arbitrary usual stopping times -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHuntStopping
open GasketDilationSpace GasketMeasurablePathKernel GasketCanonicalStrongMarkov
open GasketCanonicalUsualMarkov GasketTransition GasketTransitionLawIntegration

local notation "Ω" => C(ℝ≥0,Space)
local notation "Ωc" => fun x : Space ↦ NullMeasurableSpace Ω (law x)
local notation "forget" => PAM.ProbabilityCompletion.forget

theorem usual_complete (x : Space) : (usual x).IsComplete (law x).completion :=
  UsualStrongMarkovLimit.usual_complete (law x) filtration

theorem usual_rightContinuous (x : Space) : (usual x).IsRightContinuous :=
  UsualStrongMarkovLimit.usual_rightContinuous (law x) filtration

theorem completed_starts_at (x : Space) :
    ∀ᵐ a ∂(law x).completion, state 0 (forget (law x) a) = x :=
  (PAM.ProbabilityCompletion.measurePreserving_forget (law x)).quasiMeasurePreserving.ae
    (GasketHuntPathFacts.starts_at x)

/-- Strong Markov on the finite event of an arbitrary stopping time, under
the completed, right-continuous filtration of each original starting law. -/
theorem conditional_finite_event (x : Space) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual x) τ) (u : ℝ≥0) (hu : 0 < u)
    (f : Space → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state ((τ a).untopA + u) (forget (law x) a))
    let R (a : Ωc x) := ∫ b, f (state u b) ∂law (state (τ a).untopA (forget (law x) a))
    Integrable (F.indicator L) (law x).completion ∧
      ((law x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(law x).completion] F.indicator R :=
  UsualStrongMarkovFiniteEvent.conditional law measurable_pathLaw filtration state
    adapted_state state_continuous strongMarkov x τ hτ u hu (continuous_state_average u hu) f hf C hb

theorem zero_average (f : Space → ℝ) (hf : Measurable f) (x : Space) :
    (∫ b, f (state 0 b) ∂law x) = f x := by
  rw [integral_state 0 x f hf,transition_zero,Kernel.id_apply,integral_dirac]

/-- The same finite-event conditional identity includes zero elapsed time. -/
theorem conditional (x : Space) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual x) τ) (u : ℝ≥0)
    (f : Space → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state ((τ a).untopA + u) (forget (law x) a))
    let R (a : Ωc x) := ∫ b, f (state u b) ∂law (state (τ a).untopA (forget (law x) a))
    Integrable (F.indicator L) (law x).completion ∧
      ((law x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(law x).completion] F.indicator R := by
  by_cases hu : u = 0
  · subst u
    dsimp only
    simp only [add_zero,zero_average f hf]
    let Bc (t : ℝ≥0) (a : Ωc x) := state t (forget (law x) a)
    have ha : StronglyAdapted (usual x) Bc := by
      intro t
      have ht := CompletedBallExitTime.adapted_original (law x) state filtration adapted_state t
      exact (ht.mono ((CompletedBallExitTime.filtration (law x) filtration).le_rightCont t) le_rfl).stronglyMeasurable
    have hpre : Measurable[hτ.measurableSpace] (fun a ↦ Bc (τ a).untopA a) :=
      measurable_stoppedValue (ha.isStronglyProgressive_of_continuous
        (fun a ↦ state_continuous (forget (law x) a))) hτ
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let g (a : Ωc x) := f (Bc (τ a).untopA a)
    have hF : MeasurableSet[hτ.measurableSpace] F :=
      ((measurableSet_singleton ⊤).preimage hτ.measurable).compl
    have hg : Measurable[hτ.measurableSpace] (F.indicator g) := (hf.comp hpre).indicator hF
    have hgi : Integrable (F.indicator g) (law x).completion := by
      apply Integrable.of_bound (hg.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable C
      apply Eventually.of_forall
      intro a
      by_cases h : a ∈ F
      · rw [indicator_of_mem h]
        exact hb _
      · rw [indicator_of_notMem h,norm_zero]
        exact (norm_nonneg (f x)).trans (hb x)
    exact ⟨hgi,EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hτ.measurableSpace_le hg.stronglyMeasurable hgi)⟩
  · exact conditional_finite_event x τ hτ u (pos_iff_ne_zero.mpr hu) f hf C hb

/-- Quasi-left continuity holds at every finite limiting clock, path by path. -/
theorem quasiLeftContinuous (x : Space) (τ : ℕ → Ωc x → WithTop ℝ≥0)
    (t : Ωc x → ℝ≥0) (a : Ωc x)
    (ht : Tendsto (fun n ↦ τ n a) atTop (𝓝 (t a : WithTop ℝ≥0))) :
    Tendsto (fun n ↦ state (τ n a).untopA (forget (law x) a)) atTop
      (𝓝 (state (t a) (forget (law x) a))) :=
  ContinuousStoppingClock.tendsto_state (fun u b ↦ state u (forget (law x) b))
    (fun b ↦ state_continuous (forget (law x) b)) τ t a ht

end BCCK.GasketHuntStopping
