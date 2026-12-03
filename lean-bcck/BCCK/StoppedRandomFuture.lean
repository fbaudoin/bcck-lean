module

public import BCCK.FiniteStoppedFuture
public import BCCK.BoundedFutureRounding
public import BCCK.HeatTransitionJointContinuity

/-! # Actual bounded positive random future times from original SMP

Measurable finite upward rounding is constructed in the actual stopped past.
Finite-choice original SMP identities then converge using original a.e. paths
and the joint positive-time transition average. No random-time identity is input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.StoppedRandomFuture
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- Actual positive bounded Fτ future times satisfy the original-state stopping-test identity. -/
theorem integrable_and_setIntegral (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T)
    (r : NullMeasurableSpace Ω (P x) → ℝ≥0) (hr : Measurable[hτ.measurableSpace] r)
    (U : ℝ≥0) (hrU : ∀ ω, r ω ≤ U) (hrp : ∀ ω, 0 < r ω)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (hg : Continuous (fun q : Set.Ioi (0 : ℝ≥0) × X ↦ ∫ η, f (B q.1 η) ∂P q.2))
    (A : Set (NullMeasurableSpace Ω (P x))) (hA : MeasurableSet[hτ.measurableSpace] A) :
    let forget := PAM.ProbabilityCompletion.forget (P x)
    let F := fun ω ↦ f (B (τ (forget ω) + r ω) (forget ω))
    let G := fun ω ↦ ∫ η, f (B (r ω) η) ∂P (B (τ (forget ω)) (forget ω))
    Integrable F (P x).completion ∧ Integrable G (P x).completion ∧
      (∫ ω in A, F ω ∂(P x).completion) = ∫ ω in A, G ω ∂(P x).completion := by
  let Ωc := NullMeasurableSpace Ω (P x)
  let forget := PAM.ProbabilityCompletion.forget (P x)
  let δ : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hδ : ∀ n, 0 < δ n := by intro n; dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Q (n : ℕ) : Finset ℝ≥0 :=
    (insert U (FiniteGridStopping.grid U (δ n))).filter (fun s ↦ 0 < s)
  let b (n : ℕ) (ω : Ωc) : ℝ≥0 := BoundedFutureRounding.round r U (δ n) ω
  have hbp : ∀ n ω, 0 < b n ω :=
    fun n ω ↦ BoundedFutureRounding.round_pos r U (δ n) (hδ n) hrU hrp ω
  have hbm : ∀ n, Measurable[hτ.measurableSpace] (b n) :=
    fun n ↦ @BoundedFutureRounding.measurable_round Ωc hτ.measurableSpace r hr U (δ n)
  have hbmem : ∀ n ω, b n ω ∈ Q n := fun n ω ↦
    Finset.mem_filter.mpr ⟨BoundedFutureRounding.round_mem r U (δ n) ω, hbp n ω⟩
  let choice (n : ℕ) (ω : Ωc) : Q n := ⟨b n ω, hbmem n ω⟩
  have hcells : ∀ n (i : Q n), MeasurableSet[hτ.measurableSpace] {ω | choice n ω = i} := by
    intro n i
    have he : {ω | choice n ω = i} = {ω | b n ω = (i : ℝ≥0)} := by
      ext ω
      simp only [choice, Subtype.ext_iff, mem_ofPred_eq]
    rw [he]
    exact measurableSet_eq_fun (hbm n) measurable_const
  have hgi (n : ℕ) (i : Q n) : Continuous (fun y ↦ ∫ η, f (B (i : ℝ≥0) η) ∂P y) := by
    have hip : 0 < (i : ℝ≥0) := (Finset.mem_filter.mp i.property).2
    exact hg.comp (show Continuous (fun y : X ↦ ((⟨(i : ℝ≥0), hip⟩ : Set.Ioi (0 : ℝ≥0)), y)) by
      fun_prop)
  let F (n : ℕ) (ω : Ωc) : ℝ := f (B (τ (forget ω) + b n ω) (forget ω))
  let G (n : ℕ) (ω : Ωc) : ℝ := ∫ η, f (B (b n ω) η) ∂P (B (τ (forget ω)) (forget ω))
  have hfinite (n : ℕ) := FiniteStoppedFuture.original_smp P ℱ B hsmp x hc τ hτ T hT
    (fun i : Q n ↦ (i : ℝ≥0)) (fun i ↦ (Finset.mem_filter.mp i.property).2)
    (choice n) (hcells n) f hf C hC hb (hgi n)
  have hFi : ∀ n, Integrable (F n) (P x).completion := fun n ↦ (hfinite n).1
  have hGi : ∀ n, Integrable (G n) (P x).completion := fun n ↦ (hfinite n).2.1
  have hblim : ∀ ω, Tendsto (fun n ↦ b n ω) atTop (𝓝 (r ω)) :=
    fun ω ↦ BoundedFutureRounding.tendsto_round r U hrU δ hδ hδlim ω
  have hcc : ∀ᵐ ω : Ωc ∂(P x).completion, Continuous (fun t : ℝ≥0 ↦ B t (forget ω)) := by
    change ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω)
    exact hc
  have hFlim : ∀ᵐ ω : Ωc ∂(P x).completion,
      Tendsto (fun n ↦ F n ω) atTop (𝓝 (f (B (τ (forget ω) + r ω) (forget ω)))) := by
    filter_upwards [hcc] with ω hω
    exact hf.continuousAt.tendsto.comp
      (hω.continuousAt.tendsto.comp (tendsto_const_nhds.add (hblim ω)))
  have hGlim : ∀ᵐ ω : Ωc ∂(P x).completion,
      Tendsto (fun n ↦ G n ω) atTop
        (𝓝 (∫ η, f (B (r ω) η) ∂P (B (τ (forget ω)) (forget ω)))) := by
    apply Eventually.of_forall
    intro ω
    have ht : Tendsto (fun n ↦ (⟨b n ω, hbp n ω⟩ : Set.Ioi (0 : ℝ≥0))) atTop
        (𝓝 (⟨r ω, hrp ω⟩ : Set.Ioi (0 : ℝ≥0))) := tendsto_subtype_rng.mpr (hblim ω)
    exact hg.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have hFm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hFi n).aestronglyMeasurable) hFlim
  have hGm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hGi n).aestronglyMeasurable) hGlim
  refine ⟨Integrable.of_bound hFm C (Eventually.of_forall (fun ω ↦ hb _)),
    Integrable.of_bound hGm C
      (Eventually.of_forall (fun ω ↦
        CompletedStrongMarkovLimit.norm_average_le P B _ f C hb _)), ?_⟩
  have hFl := tendsto_integral_of_dominated_convergence (μ := (P x).completion.restrict A)
    (fun _ ↦ C) (fun n ↦ (hFi n).aestronglyMeasurable.restrict) (integrable_const C)
    (fun n ↦ Eventually.of_forall (fun ω ↦ hb _)) (ae_restrict_of_ae hFlim)
  have hGl := tendsto_integral_of_dominated_convergence (μ := (P x).completion.restrict A)
    (fun _ ↦ C) (fun n ↦ (hGi n).aestronglyMeasurable.restrict) (integrable_const C)
    (fun n ↦ Eventually.of_forall (fun ω ↦
      CompletedStrongMarkovLimit.norm_average_le P B _ f C hb _)) (ae_restrict_of_ae hGlim)
  exact tendsto_nhds_unique hFl
    (hGl.congr' (Eventually.of_forall (fun n ↦ ((hfinite n).2.2 A hA).symm)))

section Source
variable [SecondCountableTopology X]

/-- The SAME original heat-density data derive the genuine positive bounded random-future identity.
No random-future SMP or joint Feller conclusion is supplied. -/
theorem source_integrable_and_setIntegral (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration (P x) ℱ)
      (fun ω : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T)
    (r : NullMeasurableSpace Ω (P x) → ℝ≥0) (hr : Measurable[hτ.measurableSpace] r)
    (U : ℝ≥0) (hrU : ∀ ω, r ω ≤ U) (hrp : ∀ ω, 0 < r ω)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖f z‖ ≤ C)
    (μ : Measure X) (p : ℝ → X → X → ℝ) (hB : ∀ t, Measurable (B t))
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ t > 0, ∀ y z, 0 ≤ p t y z)
    (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ y, ∀ D : Set X, MeasurableSet D →
      (P y).real (B t ⁻¹' D) = ∫ z in D, p t y z ∂μ)
    (A : Set (NullMeasurableSpace Ω (P x))) (hA : MeasurableSet[hτ.measurableSpace] A) :
    let forget := PAM.ProbabilityCompletion.forget (P x)
    let F := fun ω ↦ f (B (τ (forget ω) + r ω) (forget ω))
    let G := fun ω ↦ ∫ η, f (B (r ω) η) ∂P (B (τ (forget ω)) (forget ω))
    Integrable F (P x).completion ∧ Integrable G (P x).completion ∧
      (∫ ω in A, F ω ∂(P x).completion) = ∫ ω in A, G ω ∂(P x).completion :=
  integrable_and_setIntegral P ℱ B hsmp x hc τ hτ T hT r hr U hrU hrp f hf C hC hb
    (HeatTransitionJointContinuity.continuous_average μ p P B hB hp hn hlaw f hf.measurable C hb)
    A hA

end Source

end BCCK.StoppedRandomFuture
