module

public import PAM.PredictableHilbertLp
public import PAM.HilbertStepLp
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Finite predictable rectangles

Bounded left-past rectangles, together with the initial slice, form a generating
semiring for the predictable σ-algebra. Consequently finite unions of these
rectangles approximate every predictable set for every finite predictable measure.
No right continuity or countable-generation assumption on the filtration is used.
-/

@[expose] public section

open MeasureTheory Set MeasurableSpace
open scoped NNReal ENNReal symmDiff

namespace PAM.PredictableRectangles

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bounded left-past rectangles and initial slices, including the empty set. -/
def rectangles (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) : Set (Set (ℝ≥0 × Ω)) :=
  {s | (∃ a b A, a ≤ b ∧ MeasurableSet[𝓕 a] A ∧ s = Ioc a b ×ˢ A) ∨
    (∃ A, MeasurableSet[𝓕 0] A ∧ s = {0} ×ˢ A)}

/-- Reversed and empty intervals are admitted through their empty-set representation. -/
theorem interval_mem (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (a b : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 a] A) :
    Ioc a b ×ˢ A ∈ rectangles 𝓕 := by
  by_cases hab : a ≤ b
  · exact Or.inl ⟨a, b, A, hab, hA, rfl⟩
  · have he : Ioc a b = ∅ := Ioc_eq_empty (not_lt.mpr (le_of_not_ge hab))
    rw [he, empty_prod]
    exact Or.inl ⟨0, 0, ∅, le_rfl, by simp, by simp⟩

/-- The initial generators are retained explicitly, rather than silently removed. -/
theorem initial_mem (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    {0} ×ˢ A ∈ rectangles 𝓕 := Or.inr ⟨A, hA, rfl⟩

/-- Every member of the rectangle family is actually predictable. -/
theorem measurableSet (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    {s : Set (ℝ≥0 × Ω)} (hs : s ∈ rectangles 𝓕) :
    MeasurableSet[𝓕.predictable] s := by
  rcases hs with ⟨a, b, A, _, hA, rfl⟩ | ⟨A, hA, rfl⟩
  · exact measurableSet_predictable_Ioc_prod a b hA
  · exact measurableSet_predictable_singleton_bot_prod hA

/-- The finite predictable rectangle family is a semiring of sets. -/
theorem isSetSemiring (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    IsSetSemiring (rectangles 𝓕) where
  empty_mem := by simpa using interval_mem 𝓕 0 0 (A := ∅) (by simp)
  inter_mem := by
    rintro s (⟨a, b, A, hab, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      t (⟨c, d, B, hcd, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · rw [prod_inter_prod, Ioc_inter_Ioc]
      exact interval_mem 𝓕 _ _ ((𝓕.mono (le_max_left _ _) _ hA).inter
        (𝓕.mono (le_max_right _ _) _ hB))
    · have he : (Ioc a b ×ˢ A) ∩ ({0} ×ˢ B) = ∅ := by
        ext p
        simp
        have : (0 : ℝ≥0) ≤ a := bot_le
        grind
      rw [he]
      simpa using interval_mem 𝓕 0 0 (A := ∅) (by simp)
    · have he : ({0} ×ˢ A) ∩ (Ioc c d ×ˢ B) = ∅ := by
        ext p
        simp
        have : (0 : ℝ≥0) ≤ c := bot_le
        grind
      rw [he]
      simpa using interval_mem 𝓕 0 0 (A := ∅) (by simp)
    · rw [prod_inter_prod, inter_self]
      exact initial_mem 𝓕 (hA.inter hB)
  sdiff_eq_sUnion' := by
    classical
    rintro s (⟨a, b, A, hab, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      t (⟨c, d, B, hcd, hB, rfl⟩ | ⟨B, hB, rfl⟩)
    · let U := Ioc a (min b c) ×ˢ A
      let V := Ioc (max a c) (min b d) ×ˢ (A \ B)
      let W := Ioc (max a d) b ×ˢ A
      refine ⟨{U, V, W}, ?_, ?_, ?_⟩
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact interval_mem 𝓕 _ _ hA
        · exact interval_mem 𝓕 _ _ ((𝓕.mono (le_max_left _ _) _ hA).diff
            (𝓕.mono (le_max_right _ _) _ hB))
        · exact interval_mem 𝓕 _ _ (𝓕.mono (le_max_left _ _) _ hA)
      · intro r hr q hq hrq
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr hq
        rw [Function.onFun, disjoint_left]
        rcases hr with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          simp_all [U, V, W, mem_prod, mem_Ioc] <;> grind
      · ext p
        simp [U, V, W, mem_Ioc]
        grind
    · refine ⟨{Ioc a b ×ˢ A}, by simpa using interval_mem 𝓕 a b hA, by simp, ?_⟩
      ext p
      simp
      have : (0 : ℝ≥0) ≤ a := bot_le
      grind
    · refine ⟨{{0} ×ˢ A}, by simpa using initial_mem 𝓕 hA, by simp, ?_⟩
      ext p
      simp
      have : (0 : ℝ≥0) ≤ c := bot_le
      grind
    · refine ⟨{{0} ×ˢ (A \ B)}, by simpa using initial_mem 𝓕 (hA.diff hB), by simp, ?_⟩
      ext p
      simp
      tauto

/-- Bounded rectangles generate the entire predictable σ-algebra. -/
theorem generateFrom_eq (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    generateFrom (rectangles 𝓕) = 𝓕.predictable := by
  apply le_antisymm
  · exact generateFrom_le (fun _ hs ↦ measurableSet 𝓕 hs)
  · apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact measurableSet_generateFrom (initial_mem 𝓕 hA)
    · intro a A hA
      have he : Ioi a ×ˢ A = ⋃ n : ℕ, Ioc a (max a (n : ℝ≥0)) ×ˢ A := by
        ext p
        simp only [mem_prod, mem_Ioi, mem_iUnion, mem_Ioc]
        constructor
        · rintro ⟨hp, hA⟩
          obtain ⟨n, hn⟩ := exists_nat_ge p.1
          exact ⟨n, ⟨hp, hn.trans (le_max_right _ _)⟩, hA⟩
        · rintro ⟨n, ⟨hp, _⟩, hA⟩
          exact ⟨hp, hA⟩
      rw [he]
      exact MeasurableSet.iUnion (fun n ↦ measurableSet_generateFrom (interval_mem 𝓕 _ _ hA))

/-- A countable subfamily covers all nonnegative times, including time zero. -/
theorem countable_cover (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    ∃ D : Set (Set (ℝ≥0 × Ω)), D.Countable ∧ D ⊆ rectangles 𝓕 ∧ ⋃₀ D = univ := by
  let D := insert ({0} ×ˢ (univ : Set Ω))
    (range (fun n : ℕ ↦ Ioc 0 (n : ℝ≥0) ×ˢ (univ : Set Ω)))
  refine ⟨D, (countable_range _).insert _, ?_, ?_⟩
  · rintro s (rfl | ⟨n, rfl⟩)
    · exact initial_mem 𝓕 (by simp)
    · exact interval_mem 𝓕 _ _ (by simp)
  · apply eq_univ_of_forall
    intro p
    by_cases hp : p.1 = 0
    · exact mem_sUnion.mpr ⟨{0} ×ˢ univ, mem_insert _ _, by simp [hp]⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge p.1
      exact mem_sUnion.mpr ⟨Ioc 0 (n : ℝ≥0) ×ˢ univ,
        mem_insert_of_mem _ (mem_range_self n),
        ⟨⟨lt_of_le_of_ne bot_le (Ne.symm hp), hn⟩, mem_univ _⟩⟩

/-- Genuine finite-measure approximation of every predictable set by finite
unions of bounded left-past rectangles and initial slices. -/
theorem exists_measure_symmDiff_lt
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (ν : @Measure (ℝ≥0 × Ω) 𝓕.predictable) [IsFiniteMeasure ν]
    {s : Set (ℝ≥0 × Ω)} (hs : MeasurableSet[𝓕.predictable] s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ supClosure (rectangles 𝓕), ν (t ∆ s) < ε := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (isSetSemiring 𝓕) ?_
    (generateFrom_eq 𝓕).symm hs hε
  obtain ⟨D, hD, hDC, hcover⟩ := countable_cover 𝓕
  exact ⟨D, hD, hDC, by simp [hcover]⟩

/-- The preceding approximation uses the original ambient measure on predictable
sets; trimming the σ-algebra changes no measurable-set mass. -/
theorem exists_ambient_measure_symmDiff_lt
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (ν : Measure (ℝ≥0 × Ω)) [IsFiniteMeasure ν]
    {s : Set (ℝ≥0 × Ω)} (hs : MeasurableSet[𝓕.predictable] s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ supClosure (rectangles 𝓕), ν (t ∆ s) < ε := by
  obtain ⟨t, ht, hlt⟩ := exists_measure_symmDiff_lt 𝓕
    (ν.trim (PredictableHilbertLp.predictable_le 𝓕)) hs hε
  refine ⟨t, ht, ?_⟩
  have htm : MeasurableSet[𝓕.predictable] t := by
    rw [← generateFrom_eq 𝓕]
    exact measurableSet_generateFrom_of_mem_supClosure ht
  rwa [trim_measurableSet_eq _ (htm.symmDiff hs)] at hlt

/-- Every predictable set on a finite horizon is approximated in the actual
time/sample product measure by finite unions of bounded predictable rectangles.
The approximant is contained in the same horizon. Time zero is excluded from
the horizon here and is separately product null by `HilbertStepLp.initial_slice_null`. -/
theorem exists_horizon_measure_symmDiff_lt
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : ℝ≥0) {s : Set (ℝ≥0 × Ω)} (hs : MeasurableSet[𝓕.predictable] s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ supClosure (rectangles 𝓕), t ⊆ Ioc 0 T ×ˢ univ ∧
      (HilbertStepEnergy.timeMeasure.prod μ) (t ∆ (s ∩ (Ioc 0 T ×ˢ univ))) < ε := by
  let H : Set (ℝ≥0 × Ω) := Ioc 0 T ×ˢ univ
  let ν := (HilbertStepEnergy.timeMeasure.prod μ).restrict H
  have : IsFiniteMeasure ν := by
    apply isFiniteMeasure_restrict.mpr
    rw [Measure.prod_prod, HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  obtain ⟨t, ht, hlt⟩ := exists_ambient_measure_symmDiff_lt 𝓕 ν hs hε
  refine ⟨t ∩ H, (isSetSemiring 𝓕).isSetRing_supClosure.inter_mem ht
    (subset_supClosure (interval_mem 𝓕 0 T (A := univ) (by simp))), inter_subset_right, ?_⟩
  have he : (t ∩ H) ∆ (s ∩ H) = (t ∆ s) ∩ H := by
    ext p
    simp only [mem_symmDiff, mem_inter_iff]
    tauto
  rw [he]
  have htm : MeasurableSet[𝓕.predictable] t := by
    rw [← generateFrom_eq 𝓕]
    exact measurableSet_generateFrom_of_mem_supClosure ht
  rwa [Measure.restrict_apply
    ((PredictableHilbertLp.predictable_le 𝓕) _ (htm.symmDiff hs))] at hlt

end PAM.PredictableRectangles
