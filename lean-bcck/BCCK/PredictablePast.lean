module

public import BCCK.PredictableLocalization

/-! # Actual adaptation of horizon stochastic integrals

Past-supported elementary rows have genuinely completed-past measurable
integral representatives. Closed physical spans and actual predictable-box
density extend this to every horizon-truncated conventional predictable field.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictablePast
open ElementaryTemporalIntegral PredictableLocalization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Actual integral representatives of rows ending by s are measurable in the completed s-past. -/
theorem measurable_row (s : ℝ≥0) (r : PredictableRowIntegral.Row basis) (hrs : r.b ≤ s) :
    Measurable[TemporalNoise.filtration basis (s : ℝ)]
      (PredictableRowIntegral.integral basis (FutureIntegralOrthogonality.row basis r) :
        IsonormalConstruction.Sample ι → ℝ) := by
  rw [FutureIntegralOrthogonality.integral_row]
  exact CompletedPastMeasurability.measurable_of_ae_eq basis (s : ℝ)
    (TemporalIntegralSums.measurable_elementaryIntegral basis r.a r.b s
      (r.ordered.trans hrs) hrs r.spatial r.coefficient r.coefficient.property.1)
    (integralMap_ae basis r.a r.b r.spatial r.coefficient)

/-- Actual past rows in the existing universal physical completion. -/
def pastRows (s : ℝ≥0) : Set (PredictableRowIntegral.Completed basis) :=
  {u | ∃ r : PredictableRowIntegral.Row basis, r.b ≤ s ∧ u = FutureIntegralOrthogonality.row basis r}

/-- Their actual closed physical span. -/
def pastDomain (s : ℝ≥0) : Submodule ℝ (PredictableRowIntegral.Completed basis) :=
  (Submodule.span ℝ (pastRows basis s)).topologicalClosure

/-- The genuine measurable-L² preimage of the constructed integral. -/
def measurablePreimage (s : ℝ≥0) : Submodule ℝ (PredictableRowIntegral.Completed basis) :=
  (lpMeas ℝ ℝ (TemporalNoise.filtration basis (s : ℝ)) 2 (IsonormalConstruction.law ι)).comap
    (PredictableRowIntegral.integral basis).toLinearMap

/-- This actual measurable-value subspace is closed, not an assumed adaptation property. -/
theorem isClosed_measurablePreimage (s : ℝ≥0) :
    IsClosed (measurablePreimage basis s : Set (PredictableRowIntegral.Completed basis)) :=
  (isClosed_aestronglyMeasurable (F := ℝ) (p := 2)
    ((TemporalNoise.filtration basis).le (s : ℝ))).preimage
      (PredictableRowIntegral.integral basis).continuous

/-- The actual completed past physical span has a.e. strongly past-measurable integral values. -/
theorem pastDomain_le_measurable (s : ℝ≥0) : pastDomain basis s ≤ measurablePreimage basis s := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro u ⟨r, hrs, rfl⟩
    exact (measurable_row basis s r hrs).stronglyMeasurable.aestronglyMeasurable
  · exact isClosed_measurablePreimage basis s

/-- Past-span integral values have genuine past-measurable chosen representatives. -/
theorem measurable_integral (s : ℝ≥0) (u : PredictableRowIntegral.Completed basis)
    (hu : u ∈ pastDomain basis s) :
    Measurable[TemporalNoise.filtration basis (s : ℝ)]
      (PredictableRowIntegral.integral basis u : IsonormalConstruction.Sample ι → ℝ) :=
  CompletedPastMeasurability.measurable_of_aestronglyMeasurable basis (s : ℝ)
    (PredictableRowIntegral.integral basis u) (pastDomain_le_measurable basis s hu)

/-- Actual bounded predictable boxes ending by s lie in the existing past physical span. -/
theorem box_in_pastDomain (s a b : ℝ≥0) (hab : a ≤ b) (hbs : b ≤ s)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    PredictableIntegral.intoCompleted basis
      (indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
        (PredictableSigma.measure_box_ne_top basis a b S hS) v) ∈ pastDomain basis s := by
  rw [intoCompleted_box basis a b hab S hS v]
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨boxRow basis a b hab S hS v, hbs, rfl⟩

/-- Actual continuous lift of horizon-truncated conventional predictable fields. -/
def beforeLift (s : ℝ≥0) : PredictableSigma.Space basis →L[ℝ] PredictableRowIntegral.Completed basis :=
  (PredictableIntegral.intoCompleted basis).toContinuousLinearMap.comp (before basis s)

/-- Actual preimage of the closed past physical span. -/
def pastPreimage (s : ℝ≥0) : Submodule ℝ (PredictableSigma.Space basis) :=
  (pastDomain basis s).comap (beforeLift basis s).toLinearMap

/-- Closedness follows from actual physical closedness and horizon-contraction continuity. -/
theorem isClosed_pastPreimage (s : ℝ≥0) :
    IsClosed (pastPreimage basis s : Set (PredictableSigma.Space basis)) :=
  (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (pastRows basis s))).preimage
    (beforeLift basis s).continuous

/-- Every conventional predictable horizon truncation lies in the actual past physical span. -/
theorem pastPreimage_eq_top (s : ℝ≥0) : pastPreimage basis s = ⊤ := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  apply eq_top_of_boxes basis (pastPreimage basis s) (isClosed_pastPreimage basis s)
  intro a b hab S hS v
  let d := min b s
  have he : (Ioi s ×ˢ (univ : Set (IsonormalConstruction.Sample ι)))ᶜ ∩ (Ioc a b ×ˢ S) = Ioc a d ×ˢ S := by
    ext p
    simp only [d, mem_inter_iff, mem_compl_iff, mem_prod, mem_Ioi, mem_Ioc, mem_univ,
      and_true, not_lt, le_min_iff]
    tauto
  have hcut : before basis s (indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
      (PredictableSigma.measure_box_ne_top basis a b S hS) v) =
      indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a d S hS)
        (PredictableSigma.measure_box_ne_top basis a d S hS) v := by
    change L2Indicator.contraction _ _ _ = _
    rw [L2Indicator.contraction_indicatorConst]
    exact GeneratedL2Density.indicator_congr_set he _ _ _ _ v
  change PredictableIntegral.intoCompleted basis (before basis s _) ∈ pastDomain basis s
  rw [hcut]
  by_cases had : a ≤ d
  · exact box_in_pastDomain basis s a d had (min_le_right _ _) S hS v
  · have hemt : Ioc a d ×ˢ S = ∅ := by rw [Ioc_eq_empty_of_le (le_of_not_ge had), empty_prod]
    have heq0 := GeneratedL2Density.indicator_congr_set hemt
      (PredictableSigma.measurableSet_box basis a d S hS) MeasurableSet.empty
      (PredictableSigma.measure_box_ne_top basis a d S hS) (by simp) v
    rw [heq0]
    simp

/-- Genuine localization of every horizon field into the actual past physical domain. -/
theorem before_in_pastDomain (s : ℝ≥0) (f : PredictableSigma.Space basis) :
    PredictableIntegral.intoCompleted basis (before basis s f) ∈ pastDomain basis s := by
  have hf : f ∈ pastPreimage basis s := by rw [pastPreimage_eq_top]; exact Submodule.mem_top
  exact hf

/-- Actual chosen stochastic horizon integral representatives are measurable in their completed natural past. -/
theorem measurable_before_integral (s : ℝ≥0) (f : PredictableSigma.Space basis) :
    Measurable[TemporalNoise.filtration basis (s : ℝ)]
      (PredictableIntegral.integral basis (before basis s f) : IsonormalConstruction.Sample ι → ℝ) :=
  measurable_integral basis s (PredictableIntegral.intoCompleted basis (before basis s f))
    (before_in_pastDomain basis s f)

end BCCK.PredictablePast
