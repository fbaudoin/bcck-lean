module

public import BCCK.NestedIntervalReflectedMarkov

/-! # The usual filtration of the actual reflected Gaussian path law -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalReflectedUsual

open NestedIntervalReflectedLaw NestedIntervalReflectedMarkov

abbrev usual (x : HalfLine) := UsualStrongMarkovLimit.usual (law x) filtration

local notation "Ωc" => fun x : HalfLine ↦ NullMeasurableSpace HalfPath (law x)
local notation "forget" => PAM.ProbabilityCompletion.forget

theorem usual_complete (x : HalfLine) : (usual x).IsComplete (law x).completion :=
  UsualStrongMarkovLimit.usual_complete (law x) filtration

theorem usual_rightContinuous (x : HalfLine) : (usual x).IsRightContinuous :=
  UsualStrongMarkovLimit.usual_rightContinuous (law x) filtration

theorem completed_starts_at (x : HalfLine) :
    ∀ᵐ a ∂(law x).completion, state 0 (forget (law x) a) = x :=
  (PAM.ProbabilityCompletion.measurePreserving_forget (law x)).quasiMeasurePreserving.ae
    (starts_at x)

theorem zero_average (f : HalfLine → ℝ) (hf : Measurable f) (x : HalfLine) :
    (∫ b, f (state 0 b) ∂law x) = f x := by
  rw [integral_state 0 x f hf, transition_zero, integral_dirac]

/-- Strong Markov for the usual reflected filtration on the finite event of
an arbitrary stopping time, including zero elapsed time. -/
theorem conditional (x : HalfLine) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual x) τ) (u : ℝ≥0)
    (f : HalfLine → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state ((τ a).untopA + u) (forget (law x) a))
    let R (a : Ωc x) := ∫ b, f (state u b) ∂law (state (τ a).untopA (forget (law x) a))
    Integrable (F.indicator L) (law x).completion ∧
      ((law x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(law x).completion] F.indicator R := by
  by_cases hu : u = 0
  · subst u
    dsimp only
    simp only [add_zero, zero_average f hf]
    let Bc (t : ℝ≥0) (a : Ωc x) := state t (forget (law x) a)
    have ha : StronglyAdapted (usual x) Bc := by
      intro t
      have ht := CompletedBallExitTime.adapted_original (law x) state filtration adapted_state t
      exact (ht.mono ((CompletedBallExitTime.filtration (law x) filtration).le_rightCont t)
        le_rfl).stronglyMeasurable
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
      · rw [indicator_of_notMem h, norm_zero]
        exact (norm_nonneg (f x)).trans (hb x)
    exact ⟨hgi, EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hτ.measurableSpace_le hg.stronglyMeasurable hgi)⟩
  · exact UsualStrongMarkovFiniteEvent.conditional law law.measurable filtration state
      adapted_state state_continuous strongMarkov x τ hτ u (pos_iff_ne_zero.mpr hu)
      (continuous_state_average u (pos_iff_ne_zero.mpr hu)) f hf C hb

/-- Stopped coordinate convergence at a finite limit holds on every path. -/
theorem quasiLeftContinuous (x : HalfLine) (τ : ℕ → Ωc x → WithTop ℝ≥0)
    (t : Ωc x → ℝ≥0) (a : Ωc x)
    (ht : Tendsto (fun k ↦ τ k a) atTop (𝓝 (t a : WithTop ℝ≥0))) :
    Tendsto (fun k ↦ state (τ k a).untopA (forget (law x) a)) atTop
      (𝓝 (state (t a) (forget (law x) a))) :=
  ContinuousStoppingClock.tendsto_state (fun u b ↦ state u (forget (law x) b))
    (fun b ↦ state_continuous (forget (law x) b)) τ t a ht

end BCCK.NestedIntervalReflectedUsual
