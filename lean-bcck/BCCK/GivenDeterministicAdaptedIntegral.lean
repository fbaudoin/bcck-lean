module
public import BCCK.GivenDeterministicIntegral
public import BCCK.GivenFiniteAdaptedIntegral

/-! # Actual repaired/finite adapted deterministic integrals retain original W

The coefficient class equality is transported through the PROVED repair and
backward-average construction, using the original time/sample measures.
No predictable representative or future energy is supplied by the source user.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenDeterministicAdaptedIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (u : ℝ≥0 → Ω → H)
  (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
  (ha : ∀ᵐ r ∂TemporalNoise.timeMeasure,
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hLp : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P))

include hu ha hLp in
/-- Actual repair/averaging preserves the original restricted deterministic coefficient class. -/
theorem representative_indicator_ae (T : ℝ≥0) (g : TemporalNoise.Space H)
    (hdet : (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)).indicator
        (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q ↦ g q.1)) :
    (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator
        (Function.uncurry (GivenAdaptedIntegral.representative D u))
      =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P] (fun q ↦ g (q.1 : ℝ)) := by
  have hreal : (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)).indicator
      (fun q : ℝ × Ω ↦ GivenAdaptedIntegral.representative D u q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q ↦ g q.1) := by
    filter_upwards [GivenAdaptedIntegral.representative_ae D u hu ha hLp, hdet] with q hr hd
    by_cases hq : q ∈ Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)
    · rw [indicator_of_mem hq]
      rw [indicator_of_mem hq] at hd
      exact hr.trans hd
    · simpa only [indicator_of_notMem hq] using hd
  have hh := (GivenAdaptedIntegral.measurePreserving_time D).quasiMeasurePreserving.ae_eq_comp hreal
  filter_upwards [hh] with q hq
  simpa only [Function.comp_apply, indicator_apply, mem_prod, mem_Ioc, mem_univ, and_true,
    Real.toNNReal_coe, NNReal.coe_pos, NNReal.coe_le_coe, Function.uncurry] using hq

/-- The actual adapted Ito process is the original given W on deterministic coefficients. -/
theorem process_ae (T : ℝ≥0) (g : TemporalNoise.Space H)
    (hdet : (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)).indicator
        (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q ↦ g q.1)) :
    GivenAdaptedIntegral.process D basis u hu ha hLp T =ᵐ[P] D.W g :=
  GivenDeterministicIntegral.process_ae D basis _
    (GivenAdaptedIntegral.stronglyPredictable_representative D u hu ha hLp)
    (GivenAdaptedIntegral.memLp_representative D u hu ha hLp) T g
    (representative_indicator_ae D u hu ha hLp T g hdet)

include hu in
/-- Genuine zero extension derives the original W identity from only one local energy horizon. -/
theorem finite_process_ae (T : ℝ≥0)
    (haT : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T),
      AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
    (hT : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2
      ((volume.restrict (Ioc (0 : ℝ) T)).prod P))
    (g : TemporalNoise.Space H)
    (hdet : (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)).indicator
        (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q ↦ g q.1)) :
    GivenFiniteAdaptedIntegral.process D basis u T hu haT hT T =ᵐ[P] D.W g := by
  have hcut : (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)).indicator
      (fun q : ℝ × Ω ↦ GivenFiniteAdaptedIntegral.cutoff u T q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q ↦ g q.1) := by
    filter_upwards [hdet] with q hd
    by_cases hq : q ∈ Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)
    · have hqt : q.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hq.1.2
      simpa only [indicator_of_mem hq, GivenFiniteAdaptedIntegral.cutoff, ite_eq_left hqt] using hd
    · simpa only [indicator_of_notMem hq] using hd
  exact process_ae D basis (GivenFiniteAdaptedIntegral.cutoff u T)
    (GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T hu)
    (GivenFiniteAdaptedIntegral.adapted_cutoff D u T haT)
    (GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT) T g hcut

include D in
omit [CompleteSpace H] [P.IsComplete] in
/-- Local class equality and actual temporal support give the full coefficient identity. -/
theorem indicator_eq_of_local (T : ℝ≥0) (g : TemporalNoise.Space H)
    (hg : g ∈ TemporalNoise.supported (Iic (T : ℝ)))
    (hloc : (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2)
      =ᵐ[(volume.restrict (Ioc (0 : ℝ) T)).prod P] (fun q ↦ g q.1)) :
    (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)).indicator
        (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod P] (fun q ↦ g q.1) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hmeasure : (TemporalNoise.timeMeasure.prod P).restrict
      (Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)) = (volume.restrict (Ioc (0 : ℝ) T)).prod P := by
    rw [← Measure.restrict_prod_eq_prod_univ, TemporalNoise.timeMeasure,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (0 : ℝ) T ⊆ Ioi 0 from Ioc_subset_Ioi_self)]
  have hl : ∀ᵐ q ∂TemporalNoise.timeMeasure.prod P,
      q ∈ Ioc (0 : ℝ) T ×ˢ (univ : Set Ω) → u q.1.toNNReal q.2 = g q.1 := by
    apply (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp
    rw [hmeasure]
    exact hloc
  have hmp := measurePreserving_fst (μ := TemporalNoise.timeMeasure) (ν := P)
  have hp := hmp.quasiMeasurePreserving.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi)
  have hs := hmp.quasiMeasurePreserving.ae
    ((TemporalNoise.mem_supported_iff _ measurableSet_Iic g).mp hg)
  filter_upwards [hl, hp, hs] with q hl hp hs
  by_cases hq : q ∈ Ioc (0 : ℝ) T ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem hq]
    exact hl hq
  · rw [indicator_of_notMem hq]
    exact (hs (fun h ↦ hq ⟨⟨hp, h⟩, mem_univ _⟩)).symm

end BCCK.GivenDeterministicAdaptedIntegral
