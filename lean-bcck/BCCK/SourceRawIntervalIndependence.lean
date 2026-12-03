module
public import BCCK.OriginalIntervalIndependence

/-! The middle interval is independent of the literal join of the two outer raw intervals. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
namespace BCCK.SourceRawIntervalIndependence

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

theorem middle (a b d t : ℝ) :
    Indep (D.supportedSigma (Ioo a b) ⊔ D.supportedSigma (Ioo d t))
      (D.supportedSigma (Ioo b d)) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hDis : Disjoint (Ioo a b ∪ Ioo d t) (Ioo b d) :=
    disjoint_left.mpr (fun _ hu hm ↦ hu.elim
      (fun h ↦ lt_asymm h.2 hm.1) (fun h ↦ lt_asymm h.1 hm.2))
  have hu : MeasurableSet (Ioo a b ∪ Ioo d t) := measurableSet_Ioo.union measurableSet_Ioo
  exact indep_of_indep_of_le_left
    (OriginalIntervalIndependence.independent_supportedSigma D hu measurableSet_Ioo hDis)
    (sup_le (D.supportedSigma_mono measurableSet_Ioo hu subset_union_left)
      (D.supportedSigma_mono measurableSet_Ioo hu subset_union_right))

end BCCK.SourceRawIntervalIndependence
