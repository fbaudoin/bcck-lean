module

public import BCCK.PredictableSigma
public import BCCK.GeneratedL2Density

/-! # Density of actual predictable elementary fields

The conventional predictable sigma algebra is compared with the original
physical closure of genuinely constructed row integrands.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictableDensity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The literal generators of the conventional predictable sigma algebra. -/
def generators : Set (Set (ℝ≥0 × IsonormalConstruction.Sample ι)) :=
  {s | ∃ S, MeasurableSet[PredictableSigma.filtration basis 0] S ∧ s = {0} ×ˢ S} ∪
  {s | ∃ a S, MeasurableSet[PredictableSigma.filtration basis a] S ∧ s = Ioi a ×ˢ S}

omit [CompleteSpace H] in
/-- No replacement sigma algebra is introduced by naming its actual generators. -/
theorem generateFrom_generators : MeasurableSpace.generateFrom (generators basis) =
    PredictableSigma.sigma basis := rfl

omit [CompleteSpace H] in
/-- The actual predictable generators form a pi system. -/
theorem isPiSystem_generators : IsPiSystem (generators basis) := by
  intro s hs t ht hne
  rcases hs with ⟨S, hS, rfl⟩ | ⟨a, S, hS, rfl⟩
  · rcases ht with ⟨T, hT, rfl⟩ | ⟨a, T, hT, rfl⟩
    · exact Or.inl ⟨S ∩ T, hS.inter hT, by simp only [prod_inter_prod, inter_self]⟩
    · obtain ⟨p, hp⟩ := hne
      have hz : p.1 = 0 := hp.1.1
      have hpos := hp.2.1
      rw [hz] at hpos
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ a from zero_le) hpos).elim
  · rcases ht with ⟨T, hT, rfl⟩ | ⟨c, T, hT, rfl⟩
    · obtain ⟨p, hp⟩ := hne
      have hz : p.1 = 0 := hp.2.1
      have hpos := hp.1.1
      rw [hz] at hpos
      exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ a from zero_le) hpos).elim
    · exact Or.inr ⟨max a c, S ∩ T,
        ((PredictableSigma.filtration basis).mono (le_max_left a c) S hS).inter
          ((PredictableSigma.filtration basis).mono (le_max_right a c) T hT),
        by simp only [prod_inter_prod, Ioi_inter_Ioi]⟩

/-- Actual bounded positive-time cutoffs. -/
def cutoff (n : ℕ) : Set (ℝ≥0 × IsonormalConstruction.Sample ι) :=
  Ioc 0 (n + 1 : ℝ≥0) ×ˢ univ

omit [CompleteSpace H] in
/-- Every cutoff is conventional predictable. -/
theorem measurableSet_cutoff (n : ℕ) : MeasurableSet[PredictableSigma.sigma basis] (cutoff (ι := ι) n) :=
  PredictableSigma.measurableSet_box basis 0 (n + 1) univ MeasurableSet.univ

omit [CompleteSpace H] in
/-- Cutoffs have genuinely finite original measure. -/
theorem measure_cutoff_ne_top (n : ℕ) : PredictableSigma.measure basis (cutoff (ι := ι) n) ≠ ∞ :=
  PredictableSigma.measure_box_ne_top basis 0 (n + 1) univ MeasurableSet.univ

/-- Cutoffs increase. -/
theorem monotone_cutoff : Monotone (cutoff (ι := ι)) := by
  intro n m h p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans (by exact_mod_cast Nat.add_le_add_right h 1)⟩, hp.2⟩

/-- The cutoff union misses only bottom time. -/
theorem complement_iUnion_cutoff : (⋃ n, cutoff (ι := ι) n)ᶜ = {0} ×ˢ univ := by
  ext p
  constructor
  · intro hp
    have hz : p.1 = 0 := by
      by_contra hn
      have hpos : 0 < p.1 := lt_of_le_of_ne (show (0 : ℝ≥0) ≤ p.1 from zero_le) (Ne.symm hn)
      obtain ⟨n, hn⟩ := exists_nat_gt p.1
      apply hp
      exact mem_iUnion.mpr ⟨n, ⟨hpos, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩, mem_univ _⟩
    exact ⟨hz, mem_univ _⟩
  · intro hp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hpos := hn.1.1
    rw [show p.1 = 0 from hp.1] at hpos
    exact (lt_irrefl _ hpos)

omit [CompleteSpace H] in
/-- Bottom-time events have zero original physical measure under the actual transport. -/
theorem measure_bottom : PredictableSigma.measure basis ({0} ×ˢ univ) = 0 := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  have hm : MeasurableSet ({(0 : ℝ≥0)} ×ˢ (univ : Set (IsonormalConstruction.Sample ι))) :=
    measurableSet_predictable_singleton_bot_prod (𝓕 := PredictableSigma.filtration basis) MeasurableSet.univ
  rw [PredictableSigma.measure, Measure.map_apply (PredictableSigma.measurable_lift basis) hm]
  have he : PredictableSigma.lift ⁻¹' ({0} ×ˢ (univ : Set (IsonormalConstruction.Sample ι))) =
      Iic (0 : ℝ) ×ˢ univ := by
    ext p
    simp [PredictableSigma.lift]
  rw [he, PredictableSigma.physicalMeasure, Measure.prod_prod,
    measure_univ, mul_one, TemporalNoise.timeMeasure, Measure.restrict_apply measurableSet_Iic]
  rw [inter_comm, Ioi_inter_Iic, Ioc_self, measure_empty]

omit [CompleteSpace H] in
/-- The actual finite cutoffs cover almost everywhere, without adding a time-zero hypothesis. -/
theorem measure_complement_cutoffs : PredictableSigma.measure basis (⋃ n, cutoff (ι := ι) n)ᶜ = 0 := by
  rw [complement_iUnion_cutoff]
  exact measure_bottom basis

/-- The actual integral's physical domain pulled back to conventional predictable L². -/
def domain : Submodule ℝ (PredictableSigma.Space basis) :=
  (PredictableRowIntegral.field basis).toLinearMap.range.comap (PredictableSigma.pullback basis).toLinearMap

/-- The existing integral domain is closed in conventional predictable L². -/
theorem isClosed_domain : IsClosed (domain basis : Set (PredictableSigma.Space basis)) := by
  have hc : IsClosed (Set.range (PredictableRowIntegral.field basis)) :=
    (PredictableRowIntegral.field basis).isometry.isUniformInducing.isComplete_range.isClosed
  exact hc.preimage (PredictableSigma.pullback basis).continuous

/-- Every conventional predictable L² field belongs to the constructed physical integral domain. -/
theorem domain_eq_top : domain basis = ⊤ := by
  let : MeasurableSpace (ℝ≥0 × IsonormalConstruction.Sample ι) := PredictableSigma.sigma basis
  apply GeneratedL2Density.eq_top_of_generateFrom_cutoffs (domain basis) (isClosed_domain basis)
    (generators basis) (generateFrom_generators basis).symm (isPiSystem_generators basis)
    (cutoff (ι := ι)) (measurableSet_cutoff basis) monotone_cutoff (measure_cutoff_ne_top basis)
    (measure_complement_cutoffs basis)
  · intro n v
    exact PredictableSigma.box_in_range basis 0 (n + 1) (by positivity) univ MeasurableSet.univ v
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
      · exact PredictableSigma.box_in_range basis a (n + 1) hab S hS v
      · have hemt : Ioc a (n + 1 : ℝ≥0) ×ˢ S = ∅ := by
          rw [Ioc_eq_empty_of_le (le_of_not_ge hab), empty_prod]
        have heq0 := GeneratedL2Density.indicator_congr_set hemt
          (PredictableSigma.measurableSet_box basis a (n + 1) S hS) MeasurableSet.empty
          (PredictableSigma.measure_box_ne_top basis a (n + 1) S hS) (by simp) v
        rw [heq0]
        simp

/-- All conventional predictable fields have an actual element of the previously constructed domain. -/
theorem predictable_in_range (f : PredictableSigma.Space basis) :
    PredictableSigma.pullback basis f ∈ Set.range (PredictableRowIntegral.field basis) := by
  have hf : f ∈ domain basis := by rw [domain_eq_top]; exact Submodule.mem_top
  exact hf

end BCCK.PredictableDensity
