module
public import BCCK.RestartNoiseShift
public import BCCK.GivenPredictableIntegral

/-! The additive lag map preserves predictability for the actual shifted and original noise. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartPredictableLag

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
    (D : IsonormalData.Data H Ω P) (a : ℝ≥0)
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)
local notation "ν" => TemporalNoise.timeMeasure

/-- The actual two completed filtrations have identical initial information. -/
theorem filtration_zero : (D').filtration 0 = D.filtration 0 := by
  rw [← InitialIntervalNoise.augment_initial_eq_filtration,
    ← InitialIntervalNoise.augment_initial_eq_filtration]
  congr 1
  unfold IsonormalData.Data.supportedSigma
  congr 1
  funext q
  change MeasurableSpace.comap (D.W ((S) q.val)) _ = MeasurableSpace.comap (D.W q.val) _
  have hq : q.val = 0 := by
    apply Lp.ext
    have h := (TemporalNoise.mem_supported_iff _ measurableSet_Ioo q.val).mp q.property
    filter_upwards [h,Lp.coeFn_zero H 2 ν] with t ht h₀
    exact (ht (fun ht ↦ lt_asymm ht.1 ht.2)).trans h₀.symm
  rw [hq,map_zero]

/-- Reading an original absolute time as elapsed lag maps actual predictable
events for the shifted noise to original predictable events. -/
theorem measurable_lag :
    Measurable[D.filtration.predictable,(D').filtration.predictable]
      (fun q : ℝ≥0 × Ω ↦ (q.1-a,q.2)) := by
  rw [measurable_iff_comap_le,MeasurableSpace.comap_le_iff_le_map]
  unfold Filtration.predictable
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨B,hB,rfl⟩ | ⟨s,B,hB,rfl⟩)
  · have hpre : (fun q : ℝ≥0 × Ω ↦ (q.1-a,q.2)) ⁻¹' ({⊥} ×ˢ B)
        = (Iic a ×ˢ B) := by
      ext q
      change (q.1 - a = 0 ∧ q.2 ∈ B) ↔ q.1 ≤ a ∧ q.2 ∈ B
      simp only [tsub_eq_zero_iff_le]
    rw [MeasurableSpace.map_def,hpre]
    change MeasurableSet[D.filtration.predictable] (Iic a ×ˢ B)
    have he : (Iic a ×ˢ B) = ({⊥} ×ˢ B) ∪ ((Ioi ⊥ ×ˢ B) \ (Ioi a ×ˢ B)) := by
      ext q
      simp only [mem_prod,mem_Iic,mem_union,mem_singleton_iff,Set.mem_sdiff,mem_Ioi]
      constructor
      · rintro ⟨ha,hB⟩
        rcases eq_bot_or_bot_lt q.1 with h | h
        · exact Or.inl ⟨h,hB⟩
        · exact Or.inr ⟨⟨h,hB⟩,fun hh ↦ (not_lt_of_ge ha) hh.1⟩
      · rintro (⟨h,hB⟩ | ⟨⟨_,hB⟩,hn⟩)
        · exact ⟨h ▸ bot_le,hB⟩
        · exact ⟨le_of_not_gt (fun h ↦ hn ⟨h,hB⟩),hB⟩
    rw [he]
    have hb : MeasurableSet[D.filtration 0] B := (filtration_zero D a) ▸ hB
    exact (measurableSet_predictable_singleton_bot_prod hb).union
      ((measurableSet_predictable_Ioi_prod hb).diff
        (measurableSet_predictable_Ioi_prod (D.filtration.mono (show 0 ≤ a from zero_le) B hb)))
  · have hpre : (fun q : ℝ≥0 × Ω ↦ (q.1-a,q.2)) ⁻¹' (Ioi s ×ˢ B) =
        Ioi (a+s) ×ˢ B := by
      ext q
      change (s < q.1-a ∧ q.2 ∈ B) ↔ a+s < q.1 ∧ q.2 ∈ B
      simp only [lt_tsub_iff_right,add_comm s a]
    rw [MeasurableSpace.map_def,hpre]
    exact measurableSet_predictable_Ioi_prod ((RestartNoiseShift.filtration_le D a s) _ hB)

end BCCK.RestartPredictableLag
