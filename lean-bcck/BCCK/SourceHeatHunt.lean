module

public import BCCK.SourceHeatStrongMarkov
public import BCCK.SourceHuntProperAssociation
public import BCCK.UsualStrongMarkovFiniteEvent
public import BCCK.ContinuousStoppingClock

/-! # The usual augmentation of the original all-start continuous heat laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHeatHunt

open SourceHeatStrongMarkov

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))

variable (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "T" => HeatProbabilityTransition.transition μ p k
local notation "Ω" => C(ℝ≥0, X)
local notation "P" => SourceHeatPathLaw.law μ p k hp r dw c C hdw hc hC hl hu
local notation "D" => transitionData μ p k hp r dw c C hdw hc hC hl hu
local notation "Ωc" => fun x : X ↦ NullMeasurableSpace Ω (P x)
local notation "forget" => PAM.ProbabilityCompletion.forget

include s in
/-- The literal path averages are continuous versions of the original heat semigroup. -/
theorem proper_association (u : ℝ≥0) (hpos : 0 < u) (f : Lp ℝ 2 μ) :
    Continuous (fun x ↦ ∫ a, f (state u a) ∂P x) ∧
      (s.operator u f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ a, f (state u a) ∂P x) :=
  SourceHuntProperAssociation.proper_association μ p k D s hp u hpos f

theorem integral_state (u : ℝ≥0) (x : X) (f : X → ℝ) (hf : Measurable f) :
    (∫ a, f (state u a) ∂P x) = ∫ y, f y ∂T u x := by
  rw [← row_marginal μ p k hp r dw c C hdw hc hC hl hu x u]
  exact (integral_map (measurable_state u).aemeasurable hf.aestronglyMeasurable).symm

theorem continuous_state_average (u : ℝ≥0) (hpos : 0 < u)
    (f : BoundedContinuousFunction X ℝ) : Continuous (fun x ↦ ∫ a, f (state u a) ∂P x) := by
  simp_rw [integral_state μ p k hp r dw c C hdw hc hC hl hu u _ f f.continuous.measurable]
  exact (HeatTransitionContinuity.continuous_average μ p k hp
    f f.continuous.measurable ‖f‖ f.norm_coe_le_norm).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun x : X ↦ ((⟨u,hpos⟩ : Ioi (0 : ℝ≥0)),x)))

/-- Each starting law carries its usual augmentation. -/
abbrev usual (x : X) := UsualStrongMarkovLimit.usual (P x) (DyadicPathPast.natural (X := X))

local notation "Fusual" => usual μ p k hp r dw c C hdw hc hC hl hu

theorem usual_complete (x : X) : (Fusual x).IsComplete (P x).completion :=
  UsualStrongMarkovLimit.usual_complete (P x) (DyadicPathPast.natural (X := X))

theorem usual_rightContinuous (x : X) : (Fusual x).IsRightContinuous :=
  UsualStrongMarkovLimit.usual_rightContinuous (P x) (DyadicPathPast.natural (X := X))

theorem completed_starts_at (x : X) :
    ∀ᵐ a ∂(P x).completion, state 0 (forget (P x) a) = x :=
  (PAM.ProbabilityCompletion.measurePreserving_forget (P x)).quasiMeasurePreserving.ae
    (starts_at μ p k hp r dw c C hdw hc hC hl hu x)

/-- Strong Markov at every finite event of a stopping time in the usual filtration. -/
theorem conditional_finite_event (x : X) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (Fusual x) τ) (u : ℝ≥0) (hpos : 0 < u)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, ‖f y‖ ≤ M) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state ((τ a).untopA + u) (forget (P x) a))
    let R (a : Ωc x) := ∫ b, f (state u b) ∂P (state (τ a).untopA (forget (P x) a))
    Integrable (F.indicator L) (P x).completion ∧
      ((P x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(P x).completion]
        F.indicator R :=
  UsualStrongMarkovFiniteEvent.conditional (P) (SourceHeatPathLaw.measurable_pathLaw μ p k hp r dw c C hdw hc hC hl hu) (DyadicPathPast.natural (X := X)) (state)
    (adapted_state) (state_continuous) (strongMarkov μ p k hp r dw c C hdw hc hC hl hu) x τ hτ u hpos
    (continuous_state_average μ p k hp r dw c C hdw hc hC hl hu u hpos) f hf M hb

theorem zero_average (f : X → ℝ) (hf : Measurable f) (x : X) :
    (∫ b, f (state 0 b) ∂P x) = f x := by
  rw [integral_state μ p k hp r dw c C hdw hc hC hl hu 0 x f hf,HeatProbabilityTransition.transition_zero μ p k,Kernel.id_apply,integral_dirac]

/-- The same finite-event conditional identity includes zero elapsed time. -/
theorem conditional (x : X) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (Fusual x) τ) (u : ℝ≥0)
    (f : X → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, ‖f y‖ ≤ M) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state ((τ a).untopA + u) (forget (P x) a))
    let R (a : Ωc x) := ∫ b, f (state u b) ∂P (state (τ a).untopA (forget (P x) a))
    Integrable (F.indicator L) (P x).completion ∧
      ((P x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(P x).completion] F.indicator R := by
  by_cases hzero : u = 0
  · subst u
    dsimp only
    simp only [add_zero,zero_average μ p k hp r dw c C hdw hc hC hl hu f hf]
    let Bc (t : ℝ≥0) (a : Ωc x) := state t (forget (P x) a)
    have ha : StronglyAdapted (Fusual x) Bc := by
      intro t
      have ht := CompletedBallExitTime.adapted_original (P x) (state) (DyadicPathPast.natural (X := X)) (adapted_state) t
      exact (ht.mono ((CompletedBallExitTime.filtration (P x) (DyadicPathPast.natural (X := X))).le_rightCont t) le_rfl).stronglyMeasurable
    have hpre : Measurable[hτ.measurableSpace] (fun a ↦ Bc (τ a).untopA a) :=
      measurable_stoppedValue (ha.isStronglyProgressive_of_continuous
        (fun a ↦ state_continuous (forget (P x) a))) hτ
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let g (a : Ωc x) := f (Bc (τ a).untopA a)
    have hF : MeasurableSet[hτ.measurableSpace] F :=
      ((measurableSet_singleton ⊤).preimage hτ.measurable).compl
    have hg : Measurable[hτ.measurableSpace] (F.indicator g) := (hf.comp hpre).indicator hF
    have hgi : Integrable (F.indicator g) (P x).completion := by
      apply Integrable.of_bound (hg.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable M
      apply Eventually.of_forall
      intro a
      by_cases h : a ∈ F
      · rw [indicator_of_mem h]
        exact hb _
      · rw [indicator_of_notMem h,norm_zero]
        exact (norm_nonneg (f x)).trans (hb x)
    exact ⟨hgi,EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hτ.measurableSpace_le hg.stronglyMeasurable hgi)⟩
  · exact conditional_finite_event μ p k hp r dw c C hdw hc hC hl hu x τ hτ u (pos_iff_ne_zero.mpr hzero) f hf M hb

/-- Quasi-left continuity follows on the genuine continuous path space at any finite clock. -/
theorem quasiLeftContinuous (x : X) (τ : ℕ → Ωc x → WithTop ℝ≥0)
    (t : Ωc x → ℝ≥0) (a : Ωc x)
    (ht : Tendsto (fun k ↦ τ k a) atTop (𝓝 (t a : WithTop ℝ≥0))) :
    Tendsto (fun k ↦ state (τ k a).untopA (forget (P x) a)) atTop
      (𝓝 (state (t a) (forget (P x) a))) :=
  ContinuousStoppingClock.tendsto_state (fun u b ↦ state u (forget (P x) b))
    (fun b ↦ state_continuous (forget (P x) b)) τ t a ht

end BCCK.SourceHeatHunt
