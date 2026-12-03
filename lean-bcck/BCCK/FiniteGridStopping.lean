module

public import BCCK.CompletedBallExitTime

/-! # Genuine original finite-grid stopping representatives

Null-augmented threshold events are replaced by original events BEFORE invoking
an original strong Markov property. The actual finite minimum is raw stopping.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
noncomputable section
namespace BCCK.FiniteGridStopping
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The selected finite grid always contains the deterministic fallback time. -/
def selected (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T : ℝ≥0) (ω : Ω) : Finset ℝ≥0 :=
  insert T (q.filter (fun s ↦ ω ∈ E s))

theorem selected_nonempty (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T : ℝ≥0) (ω : Ω) :
    (selected q E T ω).Nonempty := ⟨T, Finset.mem_insert_self ..⟩

/-- Actual first selected grid time, with finite deterministic fallback. -/
def first (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (selected q E T ω).min' (selected_nonempty q E T ω)

/-- The actual selected time belongs to the stated finite deterministic grid plus fallback. -/
theorem first_mem (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T : ℝ≥0) (ω : Ω) :
    first q E T ω ∈ insert T q := by
  have hm := Finset.min'_mem (selected q E T ω) (selected_nonempty q E T ω)
  change first q E T ω ∈ selected q E T ω at hm
  simp only [selected, Finset.mem_insert, Finset.mem_filter] at hm
  exact Finset.mem_insert.mpr (hm.imp_right And.left)

/-- Exact cdf as a finite union of original threshold events. -/
theorem first_le_iff (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T t : ℝ≥0) (ω : Ω) :
    first q E T ω ≤ t ↔ T ≤ t ∨ ∃ s ∈ q, ω ∈ E s ∧ s ≤ t := by
  constructor
  · intro h
    have hm := Finset.min'_mem (selected q E T ω) (selected_nonempty q E T ω)
    change first q E T ω ∈ selected q E T ω at hm
    simp only [selected, Finset.mem_insert, Finset.mem_filter] at hm
    rcases hm with he | ⟨hq, hE⟩
    · exact Or.inl (he ▸ h)
    · exact Or.inr ⟨_, hq, hE, h⟩
  · rintro (h | ⟨s, hq, hE, hs⟩)
    · exact (Finset.min'_le _ T (Finset.mem_insert_self ..)).trans h
    · have hm : s ∈ selected q E T ω :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hE⟩)
      exact (Finset.min'_le _ s hm).trans hs

/-- Every sample's actual finite grid minimum is bounded by the fallback. -/
theorem first_le (q : Finset ℝ≥0) (E : ℝ≥0 → Set Ω) (T : ℝ≥0) (ω : Ω) :
    first q E T ω ≤ T := (first_le_iff q E T T ω).mpr (Or.inl le_rfl)

/-- Original events in their literal original pasts give a genuinely RAW stopping minimum. -/
theorem isStoppingTime (ℱ : Filtration ℝ≥0 mΩ) (q : Finset ℝ≥0)
    (E : ℝ≥0 → Set Ω) (T : ℝ≥0)
    (hE : ∀ s ∈ q, MeasurableSet[ℱ s] (E s)) :
    IsStoppingTime ℱ (fun ω ↦ (first q E T ω : WithTop ℝ≥0)) := by
  intro t
  have he : {ω | (first q E T ω : WithTop ℝ≥0) ≤ t} =
      {ω | T ≤ t} ∪ ⋃ s ∈ q, (if s ≤ t then E s else ∅) := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_iUnion,
      mem_ite_empty_right]
    exact (first_le_iff q E T t ω).trans (by aesop)
  rw [he]
  apply MeasurableSet.union (MeasurableSet.const _)
  apply MeasurableSet.biUnion (Finset.countable_toSet q)
  intro s hs
  by_cases hst : s ≤ t
  · simpa only [ite_eq_left hst] using ℱ.mono hst _ (hE s hs)
  · simp only [ite_eq_right hst, MeasurableSet.empty]

/-- Simultaneous agreement of finitely many selected events preserves the actual first grid time. -/
theorem first_congr (q : Finset ℝ≥0) (E F : ℝ≥0 → Set Ω) (T : ℝ≥0) (ω : Ω)
    (he : ∀ s ∈ q, ω ∈ E s ↔ ω ∈ F s) : first q E T ω = first q F T ω := by
  apply le_antisymm
  · apply (first_le_iff q E T _ ω).mpr
    rcases (first_le_iff q F T _ ω).mp le_rfl with h | ⟨s, hs, hF, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (he s hs).mpr hF, ht⟩
  · apply (first_le_iff q F T _ ω).mpr
    rcases (first_le_iff q E T _ ω).mp le_rfl with h | ⟨s, hs, hE, ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (he s hs).mp hE, ht⟩

/-- True upward finite-grid rounding is never earlier than the time truncated at T. -/
theorem min_le_round (q : Finset ℝ≥0) (τ : Ω → ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    min (τ ω) T ≤ first q (fun s ↦ {ω | τ ω ≤ s}) T ω := by
  apply Finset.le_min'
  intro s hs
  simp only [selected, Finset.mem_insert, Finset.mem_filter, mem_ofPred_eq] at hs
  rcases hs with rfl | ⟨_, hτ⟩
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans hτ

/-- Any selected grid point above τ bounds its actual upward rounding. -/
theorem round_le (q : Finset ℝ≥0) (τ : Ω → ℝ≥0) (T s : ℝ≥0) (ω : Ω)
    (hs : s ∈ q) (hτ : τ ω ≤ s) :
    first q (fun s ↦ {ω | τ ω ≤ s}) T ω ≤ s :=
  (first_le_iff q _ T s ω).mpr (Or.inr ⟨s, hs, hτ, le_rfl⟩)

/-- Every finite-grid rounding of a completed stopping time has a GENUINE original stopping version.
Only finitely many original null events are combined, not an uncountable choice of path events. -/
theorem exists_original (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : NullMeasurableSpace Ω P ↦
        (τ (PAM.ProbabilityCompletion.forget P ω) : WithTop ℝ≥0)))
    (q : Finset ℝ≥0) (T : ℝ≥0) :
    ∃ σ : Ω → ℝ≥0,
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)) ∧
      (∀ ω, σ ω ≤ T) ∧
      (∀ ω, σ ω ∈ insert T q) ∧
      σ =ᵐ[P] first q (fun s ↦ {ω | τ ω ≤ s}) T := by
  have hr : ∀ s : ℝ≥0, ∃ A : Set Ω,
      MeasurableSet[ℱ s] A ∧ {ω | τ ω ≤ s} =ᵐ[P] A := by
    intro s
    have h := hτ s
    change ∃ A, MeasurableSet[ℱ s] A ∧
      {ω | (τ ω : WithTop ℝ≥0) ≤ s} =ᵐ[P] A at h
    simpa only [WithTop.coe_le_coe] using h
  choose E hE he using hr
  refine ⟨first q E T, isStoppingTime ℱ q E T (fun s _ ↦ hE s), first_le q E T, first_mem q E T, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ s : q, (τ ω ≤ s) = (ω ∈ E s) := by
    exact eventually_all.mpr (fun s ↦ he s)
  filter_upwards [hall] with ω hω
  apply first_congr
  intro s hs
  exact (hω ⟨s, hs⟩).symm.to_iff

/-- An explicit finite grid with step δ reaching at least T. -/
def grid (T δ : ℝ≥0) : Finset ℝ≥0 :=
  (Finset.range (Nat.ceil (T / δ) + 1)).image (fun k : ℕ ↦ (k : ℝ≥0) * δ)

/-- Every u≤T has an actual grid point at or above u and within one step. -/
theorem grid_cover (T δ : ℝ≥0) (hδ : 0 < δ) (u : ℝ≥0) (hu : u ≤ T) :
    ∃ s ∈ grid T δ, u ≤ s ∧ s ≤ u + δ := by
  refine ⟨(Nat.ceil (u / δ) : ℝ≥0) * δ, ?_, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    refine ⟨Nat.ceil (u / δ), ?_, rfl⟩
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.ceil_mono ((div_le_div_iff_of_pos_right hδ).mpr hu))
  · calc
      u = (u / δ) * δ := (div_mul_cancel₀ u (ne_of_gt hδ)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (le_of_lt hδ)
  · calc
      _ ≤ (u / δ + 1) * δ :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ u / δ from bot_le)).le
          (le_of_lt hδ)
      _ = u + δ := by rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hδ), one_mul]

/-- The explicit upward rounding is within δ, with the true deterministic truncation retained. -/
theorem round_bounds (τ : Ω → ℝ≥0) (T δ : ℝ≥0) (hδ : 0 < δ) (ω : Ω) :
    min (τ ω) T ≤ first (grid T δ) (fun s ↦ {ω | τ ω ≤ s}) T ω ∧
      first (grid T δ) (fun s ↦ {ω | τ ω ≤ s}) T ω ≤ min (τ ω) T + δ := by
  refine ⟨min_le_round _ τ T ω, ?_⟩
  by_cases hτ : τ ω ≤ T
  · obtain ⟨s, hs, hτs, hsu⟩ := grid_cover T δ hδ (τ ω) hτ
    simpa only [min_eq_left hτ] using (round_le _ τ T s ω hs hτs).trans hsu
  · rw [min_eq_right (le_of_not_ge hτ)]
    exact (first_le _ _ T ω).trans (le_add_of_nonneg_right (le_of_lt hδ))

/-- Genuine RAW bounded stopping approximations to a bounded COMPLETED stopping time.
The error is derived from the actual finite grid, not supplied as an approximation premise. -/
theorem exists_original_approx (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : NullMeasurableSpace Ω P ↦
        (τ (PAM.ProbabilityCompletion.forget P ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ σ : Ω → ℝ≥0,
      IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)) ∧
      (∀ ω, σ ω ≤ T) ∧ (Set.range σ).Finite ∧ ∀ᵐ ω ∂P, τ ω ≤ σ ω ∧ σ ω ≤ τ ω + δ := by
  obtain ⟨σ, hσ, hb, hr, he⟩ := exists_original P ℱ τ hτ (grid T δ) T
  have hf : (Set.range σ).Finite :=
    (Finset.finite_toSet (insert T (grid T δ))).subset (by
      rintro _ ⟨ω, rfl⟩
      exact hr ω)
  refine ⟨σ, hσ, hb, hf, ?_⟩
  filter_upwards [he] with ω hω
  rw [hω]
  simpa only [min_eq_left (hT ω)] using round_bounds τ T δ hδ ω

/-- Refining positive finite grids give actual raw bounded stopping times converging from above
on ONE original full-measure event. No right continuity of the raw filtration is required. -/
theorem exists_original_sequence (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (CompletedBallExitTime.filtration P ℱ)
      (fun ω : NullMeasurableSpace Ω P ↦
        (τ (PAM.ProbabilityCompletion.forget P ω) : WithTop ℝ≥0)))
    (T : ℝ≥0) (hT : ∀ ω, τ ω ≤ T) (δ : ℕ → ℝ≥0)
    (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (nhds 0)) :
    ∃ σ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime ℱ (fun ω ↦ (σ n ω : WithTop ℝ≥0))) ∧
      (∀ n ω, σ n ω ≤ T) ∧ (∀ n, (Set.range (σ n)).Finite) ∧
      ∀ᵐ ω ∂P, (∀ n, τ ω ≤ σ n ω ∧ σ n ω ≤ τ ω + δ n) ∧
        Tendsto (fun n ↦ σ n ω) atTop (nhds (τ ω)) := by
  have hex := fun n ↦ exists_original_approx P ℱ τ hτ T hT (δ n) (hδ n)
  choose σ hs hb hf he using hex
  refine ⟨σ, hs, hb, hf, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ n, τ ω ≤ σ n ω ∧ σ n ω ≤ τ ω + δ n :=
    ae_all_iff.mpr he
  filter_upwards [hall] with ω hω
  refine ⟨hω, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n ↦ τ ω + δ n) atTop (nhds (τ ω)) from ?_)
    (fun n ↦ (hω n).1) (fun n ↦ (hω n).2)
  simpa only [add_zero] using tendsto_const_nhds.add hlim

end BCCK.FiniteGridStopping
