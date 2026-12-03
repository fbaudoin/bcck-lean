module
public import BCCK.RestartNoiseShift
public import BCCK.GivenPredictableIntegral

/-! The shifted process has the actual original increment on each interval. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartShiftedIncrements

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)
  (a : ℝ≥0)
local notation "D'" => IsonormalTimeTransport.data D (TemporalExtension.shift (a:ℝ) a.property)
local notation "I" => ElementaryTemporalIntegral.interval

omit [InnerProductSpace ℝ H] in
theorem interval_add (u v : ℝ≥0) (huv : u ≤ v) (h : H) :
    I 0 u h + I u v h = I 0 v h := by
  apply Lp.ext
  filter_upwards [ElementaryTemporalIntegral.interval_ae 0 u h,
    ElementaryTemporalIntegral.interval_ae u v h, ElementaryTemporalIntegral.interval_ae 0 v h,
    Lp.coeFn_add (I 0 u h) (I u v h)] with t hu hv hw ha
  change (I 0 u h + I u v h) t = I 0 v h t
  rw [ha]
  change I 0 u h t + I u v h t = I 0 v h t
  rw [hu,hv,hw]
  simp only [NNReal.coe_zero]
  by_cases hm : t ∈ Ioc (0:ℝ) (u:ℝ)
  · have hn : t ∉ Ioc (u:ℝ) (v:ℝ) := fun h ↦ (not_lt_of_ge hm.2) h.1
    have hf : t ∈ Ioc (0:ℝ) (v:ℝ) :=
      ⟨hm.1,hm.2.trans (NNReal.coe_le_coe.mpr huv)⟩
    rw [indicator_of_mem hm,indicator_of_notMem hn,indicator_of_mem hf,add_zero]
  · by_cases hn : t ∈ Ioc (u:ℝ) (v:ℝ)
    · have hf : t ∈ Ioc (0:ℝ) (v:ℝ) := ⟨u.property.trans_lt hn.1,hn.2⟩
      rw [indicator_of_notMem hm,indicator_of_mem hn,indicator_of_mem hf,zero_add]
    · have hf : t ∉ Ioc (0:ℝ) (v:ℝ) := by
        intro ht
        exact hn ⟨lt_of_not_ge (fun hh ↦ hm ⟨ht.1,hh⟩),ht.2⟩
      rw [indicator_of_notMem hm,indicator_of_notMem hn,indicator_of_notMem hf,zero_add]

/-- The shifted zero-to-t observable is the increment of the original
indexed noise between the actual start and its translated terminal time. -/
theorem indexed_ae [CompleteSpace H] (t : ℝ≥0) (h : H) :
    (D').indexedNoise.W t h =ᵐ[P]
      (fun ω ↦ D.indexedNoise.W (a+t) h ω - D.indexedNoise.W a h ω) := by
  have hs := RestartNoiseShift.shift_interval (H := H) a 0 t h
  rw [add_zero] at hs
  change D.W ((TemporalExtension.shift (a:ℝ) a.property) (I 0 t h)) =ᵐ[P]
    fun ω ↦ D.W (I 0 (a+t) h) ω - D.W (I 0 a h) ω
  rw [hs]
  have q := D.add_ae (I 0 a h) (I a (a+t) h)
  rw [interval_add a (a+t) (le_add_of_nonneg_right t.property) h] at q
  filter_upwards [q] with ω hq
  change D.W (I 0 (a+t) h) ω = D.W (I 0 a h) ω + D.W (I a (a+t) h) ω at hq
  linarith

end BCCK.RestartShiftedIncrements
