module

public import BCCK.FiniteGridStopping

/-! # Genuine transport of stopped pasts across original-law completion

Finite-level decomposition gives ORIGINAL stopped-event representatives. An a.e.
ordering of times gives stopped-past inclusion only inside the true completed
filtration. No original strong Markov statement is applied to a completed time.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
noncomputable section
namespace BCCK.CompletedStoppingPast
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
  (ℱ : Filtration ℝ≥0 mΩ) (σ : Ω → ℝ≥0)
  (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
local notation "Ωc" => @NullMeasurableSpace Ω mΩ P
local notation "forget" => PAM.ProbabilityCompletion.forget P

include hσ in
/-- An original stopping time remains stopping in the genuinely completed original pasts. -/
theorem completed_stop : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
    (fun ω : Ωc ↦ (σ (forget ω) : WithTop ℝ≥0)) := by
  intro t
  exact PAM.IndependenceCompletion.le_augment (ℱ t) _ (hσ t)

/-- The original stopping past is contained in its actual completed counterpart. -/
theorem raw_past_le : hσ.measurableSpace ≤
    (completed_stop P ℱ σ hσ).measurableSpace := by
  intro A hA
  refine ⟨?_, fun t ↦ ?_⟩
  · exact (iSup_mono (fun t ↦ PAM.IndependenceCompletion.le_augment (ℱ t))) _ hA.1
  · exact PAM.IndependenceCompletion.le_augment (ℱ t) _ (hA.2 t)

/-- Finite original stopping ranges permit raw stopped-event representatives modulo null sets. -/
theorem completed_past_le_augment (q : Finset ℝ≥0) (hq : ∀ ω, σ ω ∈ q) :
    (completed_stop P ℱ σ hσ).measurableSpace ≤
      PAM.IndependenceCompletion.augment hσ.measurableSpace P := by
  intro A hA
  have hparts : ∀ t : ℝ≥0, ∃ D : Set Ω, MeasurableSet[ℱ t] D ∧
      (A ∩ {ω | σ ω = t}) =ᵐ[P] D := by
    intro t
    have hpart := ((completed_stop P ℱ σ hσ).measurableSet_inter_eq_iff A t).mp
      (hA.inter ((completed_stop P ℱ σ hσ).measurableSet_eq' t))
    change ∃ D, MeasurableSet[ℱ t] D ∧
      (A ∩ {ω | (σ ω : WithTop ℝ≥0) = t}) =ᵐ[P] D at hpart
    simpa only [WithTop.coe_inj] using hpart
  choose D hD he using hparts
  refine ⟨⋃ t ∈ q, D t ∩ {ω | σ ω = t}, ?_, ?_⟩
  · apply MeasurableSet.biUnion (Finset.countable_toSet q)
    intro t _
    have hlevel : MeasurableSet[ℱ t] {ω | σ ω = t} := by
      simpa only [WithTop.coe_inj] using hσ.measurableSet_eq t
    have hr := (hσ.measurableSet_inter_eq_iff (D t) t).mpr (by
      simpa only [WithTop.coe_inj] using (hD t).inter hlevel)
    simpa only [WithTop.coe_inj] using hr
  · have hall : ∀ᵐ ω ∂P, ∀ t : q, (ω ∈ A ∧ σ ω = t) = (ω ∈ D t) :=
      eventually_all.mpr (fun t ↦ he t)
    filter_upwards [hall] with ω hω
    change (ω ∈ A) = (ω ∈ ⋃ t ∈ q, D t ∩ {ω | σ ω = t})
    apply propext
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨σ ω, hq ω, (hω ⟨σ ω, hq ω⟩).mp ⟨h, rfl⟩, rfl⟩
    · rintro ⟨t, ht, hD', heq⟩
      exact ((hω ⟨t, ht⟩).mpr hD').1
/-- The finite-range statement uses the actual range, not a supplied partition or event witness. -/
theorem completed_past_le_augment_of_finite_range (hf : (Set.range σ).Finite) :
    (completed_stop P ℱ σ hσ).measurableSpace ≤
      PAM.IndependenceCompletion.augment hσ.measurableSpace P :=
  completed_past_le_augment P ℱ σ hσ hf.toFinset
    (fun ω ↦ hf.mem_toFinset.mpr (Set.mem_range_self ω))

/-- An a.e. ordering suffices for stopped-past inclusion ONLY after genuine completion. -/
theorem stopped_past_le_of_ae (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : Ωc ↦ (τ (forget ω) : WithTop ℝ≥0)))
    (hle : ∀ᵐ ω ∂P, τ ω ≤ σ ω) :
    hτ.measurableSpace ≤ (completed_stop P ℱ σ hσ).measurableSpace := by
  intro A hA
  refine ⟨hA.1, fun t ↦ ?_⟩
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P.completion)
    ((hA.2 t).inter (completed_stop P ℱ σ hσ t))
  have hlec : ∀ᵐ ω : Ωc ∂P.completion, τ (forget ω) ≤ σ (forget ω) := by
    change ∀ᵐ ω ∂P, τ ω ≤ σ ω
    exact hle
  filter_upwards [hlec] with ω hω
  change (ω ∈ A ∧ (σ (forget ω) : WithTop ℝ≥0) ≤ t) =
    ((ω ∈ A ∧ (τ (forget ω) : WithTop ℝ≥0) ≤ t) ∧
      (σ (forget ω) : WithTop ℝ≥0) ≤ t)
  apply propext
  constructor
  · rintro ⟨hA', ht⟩
    exact ⟨⟨hA', (WithTop.coe_le_coe.mpr hω).trans ht⟩, ht⟩
  · exact fun h ↦ ⟨h.1.1, h.2⟩

/-- Completed earlier stopped events have ORIGINAL later stopped-event representatives.
The later time is genuinely raw stopping, finite-range, and only a.e. later. -/
theorem earlier_past_le_augment (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : Ωc ↦ (τ (forget ω) : WithTop ℝ≥0)))
    (hle : ∀ᵐ ω ∂P, τ ω ≤ σ ω) (hf : (Set.range σ).Finite) :
    hτ.measurableSpace ≤ PAM.IndependenceCompletion.augment hσ.measurableSpace P :=
  (stopped_past_le_of_ae P ℱ σ hσ τ hτ hle).trans
    (completed_past_le_augment_of_finite_range P ℱ σ hσ hf)

end BCCK.CompletedStoppingPast
