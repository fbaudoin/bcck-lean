module

public import PAM.PredictableSetApproximation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Predictable L² density from actual rectangle indicators

Finite disjoint predictable rectangle unions, measure approximation, and L²
induction identify every a.e. strongly predictable L² class in any closed linear
subspace containing the bounded predictable rectangle indicators.
-/

@[expose] public section

open MeasureTheory Set MeasurableSpace
open scoped NNReal ENNReal Topology symmDiff

noncomputable section

namespace PAM.PredictableLpDensity

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure α}

/-- Indicators of finite disjoint unions belong to a linear subspace when the
indicators of their parts do, with measurability and finite measure explicit. -/
theorem indicator_biUnion_mem (S : Submodule ℝ (Lp E 2 ν)) (I : Finset (Set α))
    (hm : ∀ s ∈ I, MeasurableSet s) (hfin : ∀ s ∈ I, ν s ≠ ∞)
    (hd : (I : Set (Set α)).PairwiseDisjoint id) (c : E)
    (hmem : ∀ s (hs : s ∈ I), indicatorConstLp 2 (hm s hs) (hfin s hs) c ∈ S) :
    indicatorConstLp 2 (Finset.measurableSet_biUnion I hm)
      (measure_biUnion_ne_top I.finite_toSet hfin) c ∈ S := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | @insert s I hnot ih =>
    have hms := hm s (Finset.mem_insert_self _ _)
    have hfs := hfin s (Finset.mem_insert_self _ _)
    have hmI : ∀ t ∈ I, MeasurableSet t := fun t ht ↦ hm t (Finset.mem_insert_of_mem ht)
    have hfI : ∀ t ∈ I, ν t ≠ ∞ := fun t ht ↦ hfin t (Finset.mem_insert_of_mem ht)
    have hdI : (I : Set (Set α)).PairwiseDisjoint id := by
      intro t ht u hu htu
      exact hd (Finset.mem_insert_of_mem ht) (Finset.mem_insert_of_mem hu) htu
    have hdU : Disjoint s (⋃ t ∈ I, t) := by
      rw [disjoint_iUnion_right]
      intro t
      rw [disjoint_iUnion_right]
      intro ht
      exact hd (by simp) (by simp [ht]) (by intro h; exact hnot (h ▸ ht))
    have hu := indicatorConstLp_disjoint_union (p := (2 : ℝ≥0∞)) hms
      (Finset.measurableSet_biUnion I hmI) hfs
      (measure_biUnion_ne_top I.finite_toSet hfI) hdU c
    have hi := ih hmI hfI hdI (fun t ht ↦ hmem t (Finset.mem_insert_of_mem ht))
    simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using
      hu.symm ▸ S.add_mem (hmem s (by simp)) hi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every finite union from the generating semiring inherits indicator membership
from its actual bounded rectangle parts. -/
theorem indicator_supClosure_mem
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (S : Submodule ℝ (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)))
    (hrect : ∀ s ∈ PredictableRectangles.rectangles 𝓕,
      ∀ (hs : MeasurableSet s) (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞),
      ∀ c : E, indicatorConstLp 2 hs hμs c ∈ S)
    {s : Set (ℝ≥0 × Ω)} (hs : s ∈ supClosure (PredictableRectangles.rectangles 𝓕))
    (hsm : MeasurableSet s) (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞)
    (c : E) : indicatorConstLp 2 hsm hμs c ∈ S := by
  obtain ⟨P, hP⟩ := (PredictableRectangles.isSetSemiring 𝓕).mem_supClosure_iff.mp hs
  have hm t (ht : t ∈ P.parts) : MeasurableSet t :=
    (PredictableHilbertLp.predictable_le 𝓕) _ (PredictableRectangles.measurableSet 𝓕 (hP ht))
  have hf t (ht : t ∈ P.parts) : (HilbertStepEnergy.timeMeasure.prod μ) t ≠ ∞ :=
    ne_top_of_le_ne_top hμs (measure_mono (P.le ht))
  have hh := indicator_biUnion_mem S P.parts hm hf P.disjoint c
    (fun t ht ↦ hrect t (hP ht) (hm t ht) (hf t ht) c)
  have hU : (⋃ t ∈ P.parts, t) = s := by
    simpa only [Finset.sup_set_eq_biUnion, id_eq] using P.sup_parts
  simpa only [hU] using hh

/-- Closed-subspace L² induction for a.e. strongly predictable classes. Only
finite-measure predictable indicators are required, with no separability premise. -/
theorem mem_of_indicator_mem
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (S : Submodule ℝ (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)))
    (hS : IsClosed (S : Set (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))))
    (hind : ∀ (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[𝓕.predictable] s)
      (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s < ∞) (c : E),
      indicatorConstLp 2 ((PredictableHilbertLp.predictable_le 𝓕) _ hs) hμs.ne c ∈ S)
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))
    (hf : AEStronglyMeasurable[𝓕.predictable] f (HilbertStepEnergy.timeMeasure.prod μ)) :
    f ∈ S := by
  refine Lp.induction_stronglyMeasurable (PredictableHilbertLp.predictable_le 𝓕)
    (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ∞) (fun g ↦ g ∈ S) (fun c s hs hμs ↦ ?_)
      (fun g h hg hh _ _ _ hgS hhS ↦ S.add_mem hgS hhS)
      (hS.preimage continuous_subtype_val) f hf
  simpa only [Lp.simpleFunc.coe_indicatorConst] using hind s hs hμs c

/-- Every finite-measure predictable-set indicator lies in a closed subspace
containing the actual generating rectangle indicators. The approximations and
convergence in product L² are constructed from the proved set approximation. -/
theorem indicator_mem [IsFiniteMeasure μ]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (S : Submodule ℝ (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)))
    (hS : IsClosed (S : Set (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))))
    (hrect : ∀ s ∈ PredictableRectangles.rectangles 𝓕,
      ∀ (hs : MeasurableSet s) (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞),
      ∀ c : E, indicatorConstLp 2 hs hμs c ∈ S)
    {s : Set (ℝ≥0 × Ω)} (hs : MeasurableSet[𝓕.predictable] s)
    (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s < ∞) (c : E) :
    indicatorConstLp 2 ((PredictableHilbertLp.predictable_le 𝓕) _ hs) hμs.ne c ∈ S := by
  obtain ⟨t, ht, hfin, hlim⟩ := PredictableSetApproximation.exists_sequence 𝓕 μ hs hμs
  have htm n : MeasurableSet (t n) := by
    apply (PredictableHilbertLp.predictable_le 𝓕) _
    rw [← PredictableRectangles.generateFrom_eq 𝓕]
    exact measurableSet_generateFrom_of_mem_supClosure (ht n)
  have hi := tendsto_indicatorConstLp_set (p := (2 : ℝ≥0∞)) (c := c)
    (hs := (PredictableHilbertLp.predictable_le 𝓕) _ hs) (hμs := hμs.ne)
    (ht := htm) (hμt := fun n ↦ (hfin n).ne) ENNReal.ofNat_ne_top hlim
  apply hS.mem_of_tendsto hi
  exact Filter.Eventually.of_forall (fun n ↦
    indicator_supClosure_mem 𝓕 S hrect (ht n) (htm n) (hfin n).ne c)

/-- The full predictable product-L² space is contained in every closed linear
subspace containing bounded predictable rectangle indicators. This proves
predictable density without separability or right continuity assumptions. -/
theorem mem_of_aestronglyMeasurable [IsFiniteMeasure μ]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (S : Submodule ℝ (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)))
    (hS : IsClosed (S : Set (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))))
    (hrect : ∀ s ∈ PredictableRectangles.rectangles 𝓕,
      ∀ (hs : MeasurableSet s) (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞),
      ∀ c : E, indicatorConstLp 2 hs hμs c ∈ S)
    (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))
    (hf : AEStronglyMeasurable[𝓕.predictable] f (HilbertStepEnergy.timeMeasure.prod μ)) :
    f ∈ S :=
  mem_of_indicator_mem 𝓕 S hS
    (fun _ hs hμs c ↦ indicator_mem 𝓕 S hS hrect hs hμs c) f hf

end PAM.PredictableLpDensity
