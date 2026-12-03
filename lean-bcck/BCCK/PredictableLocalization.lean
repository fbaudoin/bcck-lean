module

public import BCCK.CompletedPastMeasurability
public import BCCK.L2Indicator

/-! # Localization of conventional predictable fields

Actual predictable boxes give a reusable dense test class. Original-measure
time indicator contractions then localize the constructed integral domain.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictableLocalization
open PredictableDensity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [CompleteSpace H] in
/-- Every closed predictable-L² subspace containing the actual finite predictable boxes is all L². -/
theorem eq_top_of_boxes (N : Submodule ℝ (PredictableSigma.Space basis))
    (hclosed : IsClosed (N : Set (PredictableSigma.Space basis)))
    (hbox : ∀ (a b : ℝ≥0), a ≤ b → ∀ (S : Set (IsonormalConstruction.Sample ι))
      (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H),
      indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
        (PredictableSigma.measure_box_ne_top basis a b S hS) v ∈ N) : N = ⊤ := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  apply GeneratedL2Density.eq_top_of_generateFrom_cutoffs N hclosed
    (generators basis) (generateFrom_generators basis).symm (isPiSystem_generators basis)
    (cutoff (ι := ι)) (measurableSet_cutoff basis) monotone_cutoff (measure_cutoff_ne_top basis)
    (measure_complement_cutoffs basis)
  · intro n v
    exact hbox 0 (n + 1) (by positivity) univ MeasurableSet.univ v
  · intro n v s hs
    rcases hs with ⟨S, hS, rfl⟩ | ⟨a, S, hS, rfl⟩
    · have hm : MeasurableSet ({(0 : ℝ≥0)} ×ˢ S) :=
        measurableSet_predictable_singleton_bot_prod hS
      have he : ({(0 : ℝ≥0)} ×ˢ S) ∩ cutoff (ι := ι) n = ∅ := by
        ext p
        simp only [cutoff, mem_inter_iff, mem_prod, mem_singleton_iff, mem_Ioc, mem_univ,
          and_true, mem_empty_iff_false]
        aesop
      have heq := GeneratedL2Density.indicator_congr_set he (hm.inter (measurableSet_cutoff basis n))
        MeasurableSet.empty (ne_top_of_le_ne_top (measure_cutoff_ne_top basis n)
          (measure_mono inter_subset_right)) (by simp) v
      rw [heq]
      simp
    · have hm : MeasurableSet (Ioi a ×ˢ S) := measurableSet_predictable_Ioi_prod hS
      have he : (Ioi a ×ˢ S) ∩ cutoff (ι := ι) n = Ioc a (n + 1 : ℝ≥0) ×ˢ S := by
        ext p
        simp only [cutoff, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioc, mem_univ, and_true]
        constructor
        · rintro ⟨⟨ha, hS⟩, _, hb⟩
          exact ⟨⟨ha, hb⟩, hS⟩
        · rintro ⟨⟨ha, hb⟩, hS⟩
          exact ⟨⟨ha, hS⟩, lt_of_le_of_lt (show (0 : ℝ≥0) ≤ a from zero_le) ha, hb⟩
      have heq := GeneratedL2Density.indicator_congr_set he (hm.inter (measurableSet_cutoff basis n))
        (PredictableSigma.measurableSet_box basis a (n + 1) S hS)
        (ne_top_of_le_ne_top (measure_cutoff_ne_top basis n) (measure_mono inter_subset_right))
        (PredictableSigma.measure_box_ne_top basis a (n + 1) S hS) v
      rw [heq]
      by_cases hab : a ≤ (n + 1 : ℝ≥0)
      · exact hbox a (n + 1) hab S hS v
      · have hemt : Ioc a (n + 1 : ℝ≥0) ×ˢ S = ∅ := by
          rw [Ioc_eq_empty_of_le (le_of_not_ge hab), empty_prod]
        have heq0 := GeneratedL2Density.indicator_congr_set hemt
          (PredictableSigma.measurableSet_box basis a (n + 1) S hS) MeasurableSet.empty
          (PredictableSigma.measure_box_ne_top basis a (n + 1) S hS) (by simp) v
        rw [heq0]
        simp


omit [CompleteSpace H] in
/-- The actual predictable future event at a deterministic time. -/
theorem measurableSet_after (s : ℝ≥0) :
    MeasurableSet[PredictableSigma.sigma basis] (Ioi s ×ˢ (univ : Set (IsonormalConstruction.Sample ι))) :=
  measurableSet_predictable_Ioi_prod (𝓕 := PredictableSigma.filtration basis) MeasurableSet.univ

/-- Literal future truncation on conventional predictable L², as a continuous contraction. -/
def after (s : ℝ≥0) : PredictableSigma.Space basis →L[ℝ] PredictableSigma.Space basis := by
  letI : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  exact L2Indicator.contraction (Ioi s ×ˢ univ) (measurableSet_after basis s)

/-- Literal complementary horizon truncation on conventional predictable L². -/
def before (s : ℝ≥0) : PredictableSigma.Space basis →L[ℝ] PredictableSigma.Space basis := by
  letI : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  exact L2Indicator.contraction (Ioi s ×ˢ univ)ᶜ (measurableSet_after basis s).compl

omit [CompleteSpace H] in
/-- These actual truncations split every predictable physical field. -/
theorem after_add_before (s : ℝ≥0) (f : PredictableSigma.Space basis) :
    after basis s f + before basis s f = f := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  exact L2Indicator.contraction_add_compl (Ioi s ×ˢ univ) (measurableSet_after basis s) f

/-- The actual elementary completed-domain representative of a predictable box. -/
def boxRow (a b : ℝ≥0) (hab : a ≤ b) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    PredictableRowIntegral.Row basis := ⟨a, b, hab, v, PredictableSigma.eventCoefficient basis a S hS⟩

/-- Predictable boxes lift to their actual single-row representatives, not arbitrary preimages. -/
theorem intoCompleted_box (a b : ℝ≥0) (hab : a ≤ b) (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    PredictableIntegral.intoCompleted basis
      (indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
        (PredictableSigma.measure_box_ne_top basis a b S hS) v) =
      FutureIntegralOrthogonality.row basis (boxRow basis a b hab S hS v) := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  apply (PredictableRowIntegral.field basis).injective
  rw [PredictableIntegral.physical_intoCompleted, FutureIntegralOrthogonality.row,
    PredictableRowIntegral.field_raw]
  simp only [PredictableRowIntegral.physical, Finsupp.linearCombination_single, one_smul]
  change Lp.compMeasurePreserving PredictableSigma.lift (PredictableSigma.measurePreserving_lift basis) _ =
    ElementaryTemporalIntegral.fieldMap basis a b v (PredictableSigma.eventCoefficient basis a S hS)
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  apply Lp.ext
  have hfin : PredictableSigma.physicalMeasure
      (PredictableSigma.lift ⁻¹' (Ioc a b ×ˢ S)) ≠ ∞ := by
    rw [(PredictableSigma.measurePreserving_lift basis).measure_preimage
      ((PredictableSigma.measurableSet_box basis a b S hS).nullMeasurableSet)]
    exact PredictableSigma.measure_box_ne_top basis a b S hS
  filter_upwards [indicatorConstLp_coeFn (p := 2)
      (hs := (PredictableSigma.measurableSet_box basis a b S hS).preimage
        (PredictableSigma.measurable_lift basis)) (hμs := hfin) (c := v),
    ElementaryTemporalIntegral.fieldMap_ae basis a b v (PredictableSigma.eventCoefficient basis a S hS)]
    with p hp hr
  rw [hp, hr, PredictableSigma.preimage_box]
  by_cases ht : p.1 ∈ Ioc (a : ℝ) b <;> by_cases hω : p.2 ∈ S
    <;> simp [ElementaryTemporalIntegral.elementaryField, PredictableSigma.eventCoefficient, ht, hω]

/-- Future boxes belong to the previously constructed actual closed future physical span. -/
theorem box_in_futureDomain (s a b : ℝ≥0) (hsa : s ≤ a) (hab : a ≤ b)
    (S : Set (IsonormalConstruction.Sample ι))
    (hS : MeasurableSet[TemporalNoise.filtration basis (a : ℝ)] S) (v : H) :
    PredictableIntegral.intoCompleted basis
      (indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
        (PredictableSigma.measure_box_ne_top basis a b S hS) v) ∈
      FutureIntegralOrthogonality.futureDomain basis s := by
  rw [intoCompleted_box basis a b hab S hS v]
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨boxRow basis a b hab S hS v, hsa, rfl⟩

/-- The actual continuous lift of future-truncated conventional predictable fields. -/
def afterLift (s : ℝ≥0) : PredictableSigma.Space basis →L[ℝ] PredictableRowIntegral.Completed basis :=
  (PredictableIntegral.intoCompleted basis).toContinuousLinearMap.comp (after basis s)

/-- The actual preimage of the existing closed physical future span. -/
def futurePreimage (s : ℝ≥0) : Submodule ℝ (PredictableSigma.Space basis) :=
  (FutureIntegralOrthogonality.futureDomain basis s).comap (afterLift basis s).toLinearMap

/-- This preimage is closed by genuine physical closedness and actual contraction continuity. -/
theorem isClosed_futurePreimage (s : ℝ≥0) :
    IsClosed (futurePreimage basis s : Set (PredictableSigma.Space basis)) :=
  (Submodule.isClosed_topologicalClosure
    (Submodule.span ℝ (FutureIntegralOrthogonality.futureRows basis s))).preimage (afterLift basis s).continuous

/-- Every conventional predictable future truncation lies in the actual future physical span. -/
theorem futurePreimage_eq_top (s : ℝ≥0) : futurePreimage basis s = ⊤ := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  apply eq_top_of_boxes basis (futurePreimage basis s) (isClosed_futurePreimage basis s)
  intro a b hab S hS v
  let c := max s a
  have hSc : MeasurableSet[TemporalNoise.filtration basis (c : ℝ)] S :=
    (TemporalNoise.filtration basis).mono (show (a : ℝ) ≤ c from le_max_right _ _) S hS
  have he : (Ioi s ×ˢ (univ : Set (IsonormalConstruction.Sample ι))) ∩ (Ioc a b ×ˢ S) = Ioc c b ×ˢ S := by
    ext p
    simp only [c, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioc, mem_univ, max_lt_iff]
    tauto
  have hcut : after basis s (indicatorConstLp 2 (PredictableSigma.measurableSet_box basis a b S hS)
      (PredictableSigma.measure_box_ne_top basis a b S hS) v) =
      indicatorConstLp 2 (PredictableSigma.measurableSet_box basis c b S hSc)
        (PredictableSigma.measure_box_ne_top basis c b S hSc) v := by
    change L2Indicator.contraction _ _ _ = _
    rw [L2Indicator.contraction_indicatorConst]
    exact GeneratedL2Density.indicator_congr_set he _ _ _ _ v
  change PredictableIntegral.intoCompleted basis (after basis s _) ∈
    FutureIntegralOrthogonality.futureDomain basis s
  rw [hcut]
  by_cases hcb : c ≤ b
  · exact box_in_futureDomain basis s c b (le_max_left _ _) hcb S hSc v
  · have hemt : Ioc c b ×ˢ S = ∅ := by rw [Ioc_eq_empty_of_le (le_of_not_ge hcb), empty_prod]
    have heq0 := GeneratedL2Density.indicator_congr_set hemt
      (PredictableSigma.measurableSet_box basis c b S hSc) MeasurableSet.empty
      (PredictableSigma.measure_box_ne_top basis c b S hSc) (by simp) v
    rw [heq0]
    simp

/-- Genuine localization of every actual conventional predictable field to the future domain. -/
theorem after_in_futureDomain (s : ℝ≥0) (f : PredictableSigma.Space basis) :
    PredictableIntegral.intoCompleted basis (after basis s f) ∈
      FutureIntegralOrthogonality.futureDomain basis s := by
  have hf : f ∈ futurePreimage basis s := by rw [futurePreimage_eq_top]; exact Submodule.mem_top
  exact hf

/-- The actual stochastic integral of every future-localized predictable field has zero past conditional L² expectation. -/
theorem condExpL2_after_zero (s : ℝ≥0) (f : PredictableSigma.Space basis) :
    condExpL2 ℝ ℝ ((TemporalNoise.filtration basis).le (s : ℝ))
      (PredictableIntegral.integral basis (after basis s f)) = 0 :=
  CompletedPastMeasurability.future_condExpL2_zero basis s
    (PredictableIntegral.intoCompleted basis (after basis s f)) (after_in_futureDomain basis s f)

end BCCK.PredictableLocalization
