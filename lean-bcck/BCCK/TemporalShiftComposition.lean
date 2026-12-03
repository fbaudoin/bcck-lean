module
public import BCCK.TemporalExtension
public import BCCK.IsonormalTimeTransport

/-! # Exact same-noise composition of deterministic positive-time translations -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.TemporalShiftComposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "V" => TemporalNoise.Space H
local notation "TM" => TemporalNoise.timeMeasure

/-- Elapsed time zero acts exactly as the identity on the original positive temporal space. -/
theorem shift_zero : TemporalExtension.shift (H := H) 0 le_rfl = LinearIsometry.id := by
  apply LinearIsometry.ext
  intro f
  apply Lp.ext
  filter_upwards [TemporalExtension.shift_ae 0 le_rfl f,ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))]
    with t ht ht0
  rw [ht,indicator_of_mem ht0]
  change f (t-0) = f t
  rw [sub_zero]

/-- The actual chronological shift isometries compose by adding the elapsed times. -/
theorem shift_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TemporalExtension.shift (H := H) a ha).comp (TemporalExtension.shift b hb) =
      TemporalExtension.shift (a+b) (add_nonneg ha hb) := by
  apply LinearIsometry.ext
  intro f
  apply Lp.ext
  have h := (ae_restrict_iff' (measurableSet_Ioi (a := a))).mp
    ((TemporalExtension.lag_preserving_original a ha).quasiMeasurePreserving.ae_eq_comp
      (TemporalExtension.shift_ae b hb f))
  filter_upwards [TemporalExtension.shift_ae a ha (TemporalExtension.shift b hb f),
    TemporalExtension.shift_ae (a+b) (add_nonneg ha hb) f,h] with t ht hs h
  change (TemporalExtension.shift a ha (TemporalExtension.shift b hb f)) t = _
  rw [ht,hs]
  by_cases hta : a < t
  · rw [indicator_of_mem hta]
    have ht' := h hta
    simp only [Function.comp_apply] at ht'
    rw [ht']
    by_cases htab : a+b < t
    · have hLag : t-a ∈ Ioi b := by change b < t-a; linarith
      have hFull : t ∈ Ioi (a+b) := htab
      simp only [indicator_of_mem hLag,indicator_of_mem hFull]
      congr 1
      ring
    · have hLag : t-a ∉ Ioi b := by change ¬ b < t-a; linarith
      have hFull : t ∉ Ioi (a+b) := htab
      simp only [indicator_of_notMem hLag,indicator_of_notMem hFull]
  · rw [indicator_of_notMem hta,indicator_of_notMem (show ¬ a+b < t by linarith)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

/-- The actual original noise is unchanged by identity time transport. -/
theorem data_id : IsonormalTimeTransport.data D LinearIsometry.id = D := by
  cases D
  rfl

/-- Transport on the unchanged original Ω and P respects composition exactly. -/
theorem data_comp (J K : V →ₗᵢ[ℝ] V) :
    IsonormalTimeTransport.data (IsonormalTimeTransport.data D J) K =
      IsonormalTimeTransport.data D (J.comp K) := rfl

/-- Applying actual deterministic shifts successively always uses the original noise and law. -/
theorem data_shift_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsonormalTimeTransport.data (IsonormalTimeTransport.data D (TemporalExtension.shift a ha))
        (TemporalExtension.shift b hb) =
      IsonormalTimeTransport.data D (TemporalExtension.shift (a+b) (add_nonneg ha hb)) := by
  rw [data_comp,shift_add]
end BCCK.TemporalShiftComposition
