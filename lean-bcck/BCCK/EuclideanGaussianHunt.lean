module
public import BCCK.EuclideanGaussianStrongMarkov
public import BCCK.EuclideanGaussianSemigroup
public import BCCK.SourceHuntProperAssociation
public import BCCK.UsualStrongMarkovFiniteEvent
public import BCCK.ContinuousStoppingClock

/-! # The original Euclidean Gaussian Hunt laws and heat association -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianHunt

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianPath
open EuclideanGaussianStrongMarkov EuclideanGaussianSemigroup

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "Ω" => C(ℝ≥0, Space n)
local notation "νₙ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "Ωc" => fun x : Space n ↦ NullMeasurableSpace Ω (law n x)
local notation "forget" => PAM.ProbabilityCompletion.forget

/-- The literal path averages are continuous versions of the original Gaussian semigroup. -/
theorem proper_association (u : ℝ≥0) (hu : 0 < u) (f : Lp ℝ 2 νₙ) :
    Continuous (fun x ↦ ∫ a, f (state n u a) ∂law n x) ∧
      ((semigroup n).operator u f : Xₙ → ℝ) =ᵐ[νₙ] (fun x ↦ ∫ a, f (state n u a) ∂law n x) :=
  SourceHuntProperAssociation.proper_association νₙ p (properties n) (transitionData n)
    (semigroup n) (continuous_kernel n) u hu f

theorem integral_state (u : ℝ≥0) (x : Xₙ) (f : Xₙ → ℝ) (hf : Measurable f) :
    (∫ a, f (state n u a) ∂law n x) = ∫ y, f y ∂EuclideanGaussianPath.transition n u x := by
  rw [← row_marginal n x u]
  exact (integral_map (measurable_state n u).aemeasurable hf.aestronglyMeasurable).symm

theorem continuous_state_average (u : ℝ≥0) (hu : 0 < u)
    (f : BoundedContinuousFunction Xₙ ℝ) : Continuous (fun x ↦ ∫ a, f (state n u a) ∂law n x) := by
  simp_rw [integral_state n u _ f f.continuous.measurable]
  exact (HeatTransitionContinuity.continuous_average νₙ p (properties n) (continuous_kernel n)
    f f.continuous.measurable ‖f‖ f.norm_coe_le_norm).comp
      (continuous_const.prodMk continuous_id :
        Continuous (fun x : Xₙ ↦ ((⟨u,hu⟩ : Ioi (0 : ℝ≥0)),x)))

/-- Each starting law carries its usual augmentation. -/
abbrev usual (x : Xₙ) := UsualStrongMarkovLimit.usual (law n x) (filtration n)

theorem usual_complete (x : Xₙ) : (usual n x).IsComplete (law n x).completion :=
  UsualStrongMarkovLimit.usual_complete (law n x) (filtration n)

theorem usual_rightContinuous (x : Xₙ) : (usual n x).IsRightContinuous :=
  UsualStrongMarkovLimit.usual_rightContinuous (law n x) (filtration n)

theorem completed_starts_at (x : Xₙ) :
    ∀ᵐ a ∂(law n x).completion, state n 0 (forget (law n x) a) = x :=
  (PAM.ProbabilityCompletion.measurePreserving_forget (law n x)).quasiMeasurePreserving.ae
    (starts_at n x)

/-- Strong Markov at every finite event of a stopping time in the usual filtration. -/
theorem conditional_finite_event (x : Xₙ) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual n x) τ) (u : ℝ≥0) (hu : 0 < u)
    (f : Xₙ → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state n ((τ a).untopA + u) (forget (law n x) a))
    let R (a : Ωc x) := ∫ b, f (state n u b) ∂law n (state n (τ a).untopA (forget (law n x) a))
    Integrable (F.indicator L) (law n x).completion ∧
      ((law n x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(law n x).completion]
        F.indicator R :=
  UsualStrongMarkovFiniteEvent.conditional (law n) (measurable_pathLaw n) (filtration n) (state n)
    (adapted_state n) (state_continuous n) (strongMarkov n) x τ hτ u hu
    (continuous_state_average n u hu) f hf C hb

theorem zero_average (f : Xₙ → ℝ) (hf : Measurable f) (x : Xₙ) :
    (∫ b, f (state n 0 b) ∂law n x) = f x := by
  rw [integral_state n 0 x f hf,transition_zero n,Kernel.id_apply,integral_dirac]

/-- The same finite-event conditional identity includes zero elapsed time. -/
theorem conditional (x : Xₙ) (τ : Ωc x → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual n x) τ) (u : ℝ≥0)
    (f : Xₙ → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let L (a : Ωc x) := f (state n ((τ a).untopA + u) (forget (law n x) a))
    let R (a : Ωc x) := ∫ b, f (state n u b) ∂law n (state n (τ a).untopA (forget (law n x) a))
    Integrable (F.indicator L) (law n x).completion ∧
      ((law n x).completion)[F.indicator L | hτ.measurableSpace] =ᵐ[(law n x).completion] F.indicator R := by
  by_cases hu : u = 0
  · subst u
    dsimp only
    simp only [add_zero,zero_average n f hf]
    let Bc (t : ℝ≥0) (a : Ωc x) := state n t (forget (law n x) a)
    have ha : StronglyAdapted (usual n x) Bc := by
      intro t
      have ht := CompletedBallExitTime.adapted_original (law n x) (state n) (filtration n) (adapted_state n) t
      exact (ht.mono ((CompletedBallExitTime.filtration (law n x) (filtration n)).le_rightCont t) le_rfl).stronglyMeasurable
    have hpre : Measurable[hτ.measurableSpace] (fun a ↦ Bc (τ a).untopA a) :=
      measurable_stoppedValue (ha.isStronglyProgressive_of_continuous
        (fun a ↦ state_continuous n (forget (law n x) a))) hτ
    let F : Set (Ωc x) := {a | τ a ≠ ⊤}
    let g (a : Ωc x) := f (Bc (τ a).untopA a)
    have hF : MeasurableSet[hτ.measurableSpace] F :=
      ((measurableSet_singleton ⊤).preimage hτ.measurable).compl
    have hg : Measurable[hτ.measurableSpace] (F.indicator g) := (hf.comp hpre).indicator hF
    have hgi : Integrable (F.indicator g) (law n x).completion := by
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
  · exact conditional_finite_event n x τ hτ u (pos_iff_ne_zero.mpr hu) f hf C hb

/-- Quasi-left continuity follows on the genuine continuous path space at any finite clock. -/
theorem quasiLeftContinuous (x : Xₙ) (τ : ℕ → Ωc x → WithTop ℝ≥0)
    (t : Ωc x → ℝ≥0) (a : Ωc x)
    (ht : Tendsto (fun k ↦ τ k a) atTop (𝓝 (t a : WithTop ℝ≥0))) :
    Tendsto (fun k ↦ state n (τ k a).untopA (forget (law n x) a)) atTop
      (𝓝 (state n (t a) (forget (law n x) a))) :=
  ContinuousStoppingClock.tendsto_state (fun u b ↦ state n u (forget (law n x) b))
    (fun b ↦ state_continuous n (forget (law n x) b)) τ t a ht

end BCCK.EuclideanGaussianHunt
