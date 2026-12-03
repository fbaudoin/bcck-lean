module
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Strict positive shifts of stopping times in the right-continuous filtration -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section

namespace BCCK.RightFiltrationStopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)

theorem rightCont_le_of_lt {s t : ℝ≥0} (h : s < t) :
    ℱ.rightCont s ≤ ℱ t := by
  rw [Filtration.rightCont_eq]
  exact iInf₂_le t h

theorem iSup_rightCont_eq : (⨆ t, ℱ.rightCont t) = ⨆ t, ℱ t := by
  apply le_antisymm
  · exact iSup_le (fun t ↦ (rightCont_le_of_lt ℱ (lt_add_of_pos_right t zero_lt_one)).trans
      (le_iSup _ (t+1)))
  · exact iSup_mono (fun t ↦ ℱ.le_rightCont t)

instance rightCont_isComplete (P : Measure Ω) [ℱ.IsComplete P] :
    ℱ.rightCont.IsComplete P where
  measurableSet_of_null _ hA t := by
    rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf]
    intro s
    rw [MeasurableSpace.measurableSet_iInf]
    exact fun _ ↦ Filtration.IsComplete.measurableSet_of_null (𝓕 := ℱ) (μ := P) hA s

private theorem shifted_le_eq (τ : Ω → ℝ≥0) {δ t : ℝ≥0} (h : δ ≤ t) :
    {a | ((τ a+δ : ℝ≥0) : WithTop ℝ≥0) ≤ t} = {a | (τ a : WithTop ℝ≥0) ≤ ((t-δ : ℝ≥0) : WithTop ℝ≥0)} := by
  ext a
  simp only [mem_ofPred_eq, WithTop.coe_le_coe]
  exact (le_tsub_iff_right h).symm

/-- A strictly positive deterministic shift of a right-continuous stopping time
is a genuine stopping time in the underlying filtration. -/
theorem shift (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ.rightCont (fun a ↦ (τ a : WithTop ℝ≥0)))
    {δ : ℝ≥0} (hδ : 0 < δ) :
    IsStoppingTime ℱ (fun a ↦ ((τ a+δ : ℝ≥0) : WithTop ℝ≥0)) := by
  intro t
  by_cases h : δ ≤ t
  · rw [shifted_le_eq τ h]
    exact rightCont_le_of_lt ℱ (tsub_lt_self (hδ.trans_le h) hδ) _ (hτ (t-δ))
  · have he : {a | ((τ a+δ : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_empty_iff_false, iff_false]
      exact fun h' ↦ h ((le_add_of_nonneg_left (show 0 ≤ τ a from zero_le)).trans h')
    rw [he]
    exact @MeasurableSet.empty Ω (ℱ t)

/-- Events in the right-continuous stopped past belong to the underlying stopped
past after any strictly positive deterministic shift. -/
theorem stopped_past_le_shift (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ.rightCont (fun a ↦ (τ a : WithTop ℝ≥0)))
    {δ : ℝ≥0} (hδ : 0 < δ) :
    hτ.measurableSpace ≤ (shift ℱ τ hτ hδ).measurableSpace := by
  intro A hA
  refine ⟨iSup_rightCont_eq ℱ ▸ hA.1, fun t ↦ ?_⟩
  by_cases h : δ ≤ t
  · rw [shifted_le_eq τ h]
    exact rightCont_le_of_lt ℱ (tsub_lt_self (hδ.trans_le h) hδ) _ (hA.2 (t-δ))
  · have he : {a | ((τ a+δ : ℝ≥0) : WithTop ℝ≥0) ≤ t} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_empty_iff_false, iff_false]
      exact fun h' ↦ h ((le_add_of_nonneg_left (show 0 ≤ τ a from zero_le)).trans h')
    rw [he, inter_empty]
    exact @MeasurableSet.empty Ω (ℱ t)

end BCCK.RightFiltrationStopping
