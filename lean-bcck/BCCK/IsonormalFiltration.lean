module
public import BCCK.GivenHilbertWienerFirst
public import BCCK.L2Indicator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! # The given all-test source past equals its actual interval-noise past

Actual interval density and literal time truncation recover every original
past-supported isonormal test. No filtration equality or sample-space map is
supplied as a premise.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.IsonormalFiltration
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [P.IsComplete] in
include D basis in
/-- Genuine original interval density, transported through the proved actual onto map. -/
theorem mem_of_intervals (M : Submodule ℝ (TemporalNoise.Space H))
    (hM : IsClosed (M : Set (TemporalNoise.Space H)))
    (hint : ∀ a b v, ElementaryTemporalIntegral.interval a b v ∈ M) (f : TemporalNoise.Space H) : f ∈ M := by
  let E := GivenHilbertWienerFirst.temporalEquivalence D basis
  let S := M.comap E.toLinearMap
  have hs : IsClosed (S : Set (PAM.OrderedWienerFirst.Domain (HilbertNoisePresentation.unitMass (H := H)) D.indexedNoise)) := hM.preimage E.continuous
  have hm := PAM.OrderedWienerDensity.mem_of_cutoffs
    (HilbertNoisePresentation.unitMass (H := H)) D.indexedNoise S hs
    (fun a b v => by
      change E (PAM.OrderedWienerFirst.cutoff _ _ a b v) ∈ M
      rw [GivenHilbertWienerFirst.temporalEquivalence_cutoff]
      exact hint a b v) (E.symm f)
  change E (E.symm f) ∈ M at hm
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hm

omit [CompleteSpace H] in
/-- Literal restriction of an interval is the interval with both endpoints truncated at t. -/
theorem truncate_interval (t a b : ℝ≥0) (v : H) :
    L2Indicator.contraction (μ := TemporalNoise.timeMeasure) (Iic (t : ℝ)) measurableSet_Iic
      (ElementaryTemporalIntegral.interval a b v) =
        ElementaryTemporalIntegral.interval (min a t) (min b t) v := by
  apply Lp.ext
  filter_upwards [L2Indicator.contraction_ae (μ := TemporalNoise.timeMeasure)
      (Iic (t : ℝ)) measurableSet_Iic (ElementaryTemporalIntegral.interval a b v),
    ElementaryTemporalIntegral.interval_ae a b v,
    ElementaryTemporalIntegral.interval_ae (min a t) (min b t) v] with r hc hab hmin
  rw [hc, hmin]
  have he : r ∈ Iic (t : ℝ) ∧ r ∈ Ioc (a : ℝ) (b : ℝ) ↔
      r ∈ Ioc ((min a t : ℝ≥0) : ℝ) ((min b t : ℝ≥0) : ℝ) := by
    simp only [mem_Iic, mem_Ioc, NNReal.coe_min, min_lt_iff, le_min_iff]
    constructor
    · rintro ⟨hrt, har, hrb⟩
      exact ⟨Or.inl har, hrb, hrt⟩
    · rintro ⟨har | htr, hrb, hrt⟩
      · exact ⟨hrt, har, hrb⟩
      · exact False.elim ((not_lt_of_ge hrt) htr)
  by_cases ht : r ∈ Iic (t : ℝ)
  · rw [indicator_of_mem ht, hab]
    by_cases hr : r ∈ Ioc (a : ℝ) (b : ℝ)
    · rw [indicator_of_mem hr, indicator_of_mem (he.mp ⟨ht, hr⟩)]
    · rw [indicator_of_notMem hr, indicator_of_notMem (fun h => hr (he.mpr h).2)]
  · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (he.mpr h).1)]

omit [CompleteSpace H] in
/-- Truncation fixes exactly the original supported tests needed by the source past. -/
theorem truncate_eq_self (t : ℝ≥0) (f : TemporalNoise.Space H)
    (hf : f ∈ TemporalNoise.supported (Iic (t : ℝ))) :
    L2Indicator.contraction (μ := TemporalNoise.timeMeasure) (Iic (t : ℝ)) measurableSet_Iic f = f := by
  apply Lp.ext
  filter_upwards [L2Indicator.contraction_ae (μ := TemporalNoise.timeMeasure)
    (Iic (t : ℝ)) measurableSet_Iic f,
    (TemporalNoise.mem_supported_iff _ measurableSet_Iic f).mp hf] with r hr hs
  rw [hr]
  by_cases ht : r ∈ Iic (t : ℝ)
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht, hs ht]

omit [P.IsComplete] in
/-- Every ordered interval noise class is the actual difference of the original initial-interval coordinates. -/
theorem interval_noise_ae (a b : ℝ≥0) (hab : a ≤ b) (v : H) :
    D.noise (ElementaryTemporalIntegral.interval a b v) =ᵐ[P]
      (fun ω => D.indexedNoise.W b v ω - D.indexedNoise.W a v ω) := by
  have he : ElementaryTemporalIntegral.interval 0 b v - ElementaryTemporalIntegral.interval 0 a v =
      ElementaryTemporalIntegral.interval a b v := by
    rw [PredictableRowIntegral.interval_split 0 a b (by positivity) hab v, add_sub_cancel_left]
  change (D.linear (ElementaryTemporalIntegral.interval a b v) : Ω → ℝ) =ᵐ[P] _
  rw [← he, map_sub]
  exact (Lp.coeFn_sub _ _).trans ((D.noise_ae _).sub (D.noise_ae _))

/-- Actual interval-noise classes ending by t are coarsely measurable in their generic original past. -/
theorem interval_past (t a b : ℝ≥0) (ha : a ≤ t) (hb : b ≤ t) (v : H) :
    AEStronglyMeasurable[PAM.SpatialNoiseFiltration.completedNatural
      D.indexedNoise.W D.indexedNoise.measurable P t]
        (D.noise (ElementaryTemporalIntegral.interval a b v) : Ω → ℝ) P := by
  by_cases hab : a ≤ b
  · have hm := (PAM.SpatialNoiseFiltration.measurable_completedNatural D.indexedNoise.W
      D.indexedNoise.measurable (μ := P) hb v).sub
        (PAM.SpatialNoiseFiltration.measurable_completedNatural D.indexedNoise.W
          D.indexedNoise.measurable (μ := P) ha v)
    exact hm.stronglyMeasurable.aestronglyMeasurable.congr (interval_noise_ae D a b hab v).symm
  · have hz : ElementaryTemporalIntegral.interval a b v = 0 := by
      unfold ElementaryTemporalIntegral.interval
      simp only [Ioc_eq_empty_of_le (show (b : ℝ) ≤ a from (le_of_not_ge hab)), indicatorConstLp_empty]
    have hn : D.noise (ElementaryTemporalIntegral.interval a b v) = 0 := by
      change D.linear _ = 0
      rw [hz, map_zero]
    rw [hn]
    exact stronglyMeasurable_const.aestronglyMeasurable.congr (Lp.coeFn_zero ℝ 2 P).symm

include basis in
/-- Supported-test measurability follows from actual closed L² measurability, interval density and truncation. -/
theorem supported_aestronglyMeasurable (t : ℝ≥0) (f : TemporalNoise.Space H)
    (hf : f ∈ TemporalNoise.supported (Iic (t : ℝ))) :
    AEStronglyMeasurable[PAM.SpatialNoiseFiltration.completedNatural
      D.indexedNoise.W D.indexedNoise.measurable P t] (D.W f) P := by
  let σ := PAM.SpatialNoiseFiltration.completedNatural D.indexedNoise.W D.indexedNoise.measurable P t
  let : MeasurableSpace Ω := mΩ
  let A := D.isometry.toContinuousLinearMap.comp
    (L2Indicator.contraction (μ := TemporalNoise.timeMeasure) (Iic (t : ℝ)) measurableSet_Iic)
  let M : Submodule ℝ (TemporalNoise.Space H) := (lpMeas ℝ ℝ σ 2 P).comap A.toLinearMap
  have hM : IsClosed (M : Set (TemporalNoise.Space H)) :=
    (isClosed_aestronglyMeasurable ((PAM.SpatialNoiseFiltration.completedNatural D.indexedNoise.W D.indexedNoise.measurable P).le t)).preimage A.continuous
  have hmem : f ∈ M := mem_of_intervals D basis M hM (fun a b v => by
    change AEStronglyMeasurable[σ] (D.noise
      (L2Indicator.contraction (μ := TemporalNoise.timeMeasure) (Iic (t : ℝ)) measurableSet_Iic
        (ElementaryTemporalIntegral.interval a b v)) : Ω → ℝ) P
    rw [truncate_interval]
    exact interval_past D t (min a t) (min b t) (min_le_right _ _) (min_le_right _ _) v) f
  change AEStronglyMeasurable[σ] (D.noise
    (L2Indicator.contraction (μ := TemporalNoise.timeMeasure) (Iic (t : ℝ)) measurableSet_Iic f) : Ω → ℝ) P at hmem
  rw [truncate_eq_self t f hf] at hmem
  exact hmem.congr (D.noise_ae f)

include basis in
/-- Every literal original supported W observable is measurable in the completed generic interval past. -/
theorem supported_measurable (t : ℝ≥0) (f : TemporalNoise.Space H)
    (hf : f ∈ TemporalNoise.supported (Iic (t : ℝ))) :
    Measurable[PAM.SpatialNoiseFiltration.completedNatural
      D.indexedNoise.W D.indexedNoise.measurable P t] (D.W f) := by
  have hm := supported_aestronglyMeasurable D basis t f hf
  intro B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    (𝓕 := PAM.SpatialNoiseFiltration.completedNatural D.indexedNoise.W D.indexedNoise.measurable P)
    (μ := P) (hm.measurable_mk hB)
  filter_upwards [hm.ae_eq_mk] with ω hω
  simp only [mem_preimage, hω]

include basis in
/-- The source ALL-supported-tests past is contained in the actual interval-coordinate completed past. -/
theorem source_le_indexed : D.filtration ≤ PAM.SpatialNoiseFiltration.completedNatural
    D.indexedNoise.W D.indexedNoise.measurable P := by
  apply PAM.IndependenceCompletion.augmentFiltration_le
  intro t
  change D.supportedSigma (Iic (t : ℝ)) ≤ _
  apply iSup_le
  intro f
  exact (supported_measurable D basis t f f.property).comap_le

include basis in
/-- Exact original source filtration equality, without adding right continuity or changing Ω/P. -/
theorem filtration_eq : D.filtration = PAM.SpatialNoiseFiltration.completedNatural
    D.indexedNoise.W D.indexedNoise.measurable P :=
  le_antisymm (source_le_indexed D basis) D.indexedNatural_le

end BCCK.IsonormalFiltration
