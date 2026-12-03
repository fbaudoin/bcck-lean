module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Independence and null-set augmentation

The augmentation here adjoins every ambient-measure null set, rather than only
sets null for a trimmed measure. It consists exactly of sets almost everywhere
equal to sets in the original sigma algebra. Independence survives augmentation
on both sides. On a complete ambient probability space this gives a completed
filtration; no right-continuous enlargement is taken.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set

namespace PAM.IndependenceCompletion

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Adjoin all ambient-measure null sets to a sigma algebra. -/
@[instance_reducible]
def augment (m : MeasurableSpace Ω) (μ : @Measure Ω m₀) : MeasurableSpace Ω :=
  eventuallyMeasurableSpace m (ae μ)

/-- The augmentation has the exact almost-everywhere event characterization. -/
theorem measurableSet_augment_iff (m : MeasurableSpace Ω) (s : Set Ω) :
    MeasurableSet[augment m μ] s ↔ ∃ t, MeasurableSet[m] t ∧ s =ᵐ[μ] t := Iff.rfl

/-- The original sigma algebra is contained in its augmentation. -/
theorem le_augment (m : MeasurableSpace Ω) : m ≤ augment m μ :=
  le_eventuallyMeasurableSpace

/-- Augmentation is monotone in the original sigma algebra. -/
theorem augment_mono {m n : MeasurableSpace Ω} (h : m ≤ n) :
    augment m μ ≤ augment n μ := by
  rintro s ⟨t, ht, hst⟩
  exact ⟨t, h _ ht, hst⟩

/-- Every ambient null set belongs to the augmentation. -/
theorem measurableSet_augment_of_null (m : MeasurableSpace Ω) {s : Set Ω}
    (hs : μ s = 0) : MeasurableSet[augment m μ] s :=
  ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hs⟩

/-- The augmentation is the smallest extension containing all ambient null sets. -/
theorem augment_le_of_contains_null {m n : MeasurableSpace Ω} (hmn : m ≤ n)
    (hn : ∀ s : Set Ω, μ s = 0 → MeasurableSet[n] s) : augment m μ ≤ n := by
  rintro s ⟨t, ht, hst⟩
  rw [← symmDiff_symmDiff_cancel_left t s]
  exact (hmn _ ht).symmDiff (hn _ (measure_symmDiff_eq_zero_iff.mpr hst.symm))

/-- On a complete ambient space augmentation stays inside the ambient sigma algebra. -/
theorem augment_le [μ.IsComplete] {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    augment m μ ≤ m₀ :=
  augment_le_of_contains_null hm (fun _ hs ↦ measurableSet_of_null hs)

/-- Independence of events is unchanged by adjoining null events on both sides. -/
theorem indep_augment {m n : MeasurableSpace Ω} (h : Indep m n μ) :
    Indep (augment m μ) (augment n μ) μ := by
  apply (Indep_iff _ _ _).mpr
  rintro s t ⟨s', hs', hss'⟩ ⟨t', ht', htt'⟩
  rw [measure_congr (EventuallyEqSet.inter hss' htt'), measure_congr hss',
    measure_congr htt']
  exact (Indep_iff _ _ _).mp h s' t' hs' ht'

/-- Independence also survives augmentation of the past sigma algebra alone. -/
theorem indep_augment_left {m n : MeasurableSpace Ω} (h : Indep m n μ) :
    Indep (augment m μ) n μ :=
  indep_of_indep_of_le_right (indep_augment h) (le_augment n)

variable [Preorder ι] [μ.IsComplete]

/-- Complete a filtration by ambient null sets, without right-continuous augmentation. -/
def augmentFiltration (𝓕 : Filtration ι m₀) (μ : Measure Ω) [μ.IsComplete] :
    Filtration ι m₀ where
  seq i := augment (𝓕 i) μ
  mono' _ _ hij := augment_mono (𝓕.mono hij)
  le' i := augment_le (𝓕.le i)

/-- The completed filtration contains the original filtration. -/
theorem le_augmentFiltration (𝓕 : Filtration ι m₀) :
    𝓕 ≤ augmentFiltration 𝓕 μ :=
  fun i ↦ le_augment (𝓕 i)

/-- Every time slice contains every ambient null set. -/
instance augmentFiltration_isComplete (𝓕 : Filtration ι m₀) :
    (augmentFiltration 𝓕 μ).IsComplete μ where
  measurableSet_of_null _ hs _ := measurableSet_augment_of_null _ hs

/-- This is the least complete filtration containing the original filtration. -/
theorem augmentFiltration_le {𝓕 𝓖 : Filtration ι m₀} [𝓖.IsComplete μ]
    (h : 𝓕 ≤ 𝓖) : augmentFiltration 𝓕 μ ≤ 𝓖 := by
  intro i
  exact augment_le_of_contains_null (h i)
    (fun _ hs ↦ Filtration.IsComplete.measurableSet_of_null (𝓕 := 𝓖) (μ := μ) hs i)

/-- Future independence transfers to the corresponding completed past time slice. -/
theorem indep_augmentFiltration (𝓕 : Filtration ι m₀) (i : ι)
    {n : MeasurableSpace Ω} (h : Indep (𝓕 i) n μ) :
    Indep (augmentFiltration 𝓕 μ i) n μ :=
  indep_augment_left h

end PAM.IndependenceCompletion
