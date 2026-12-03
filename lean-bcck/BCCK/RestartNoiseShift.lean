module
public import BCCK.ShiftedIntervalSigma
public import BCCK.InitialIntervalNoise
public import BCCK.ElementaryTemporalIntegral

/-! Literal additive translations of the original deterministic noise tests. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.RestartNoiseShift

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) (a : ℝ≥0)
local notation "S" => TemporalExtension.shift (a:ℝ) a.property
local notation "D'" => IsonormalTimeTransport.data D (S)
local notation "I" => ElementaryTemporalIntegral.interval
local notation "ν" => TemporalNoise.timeMeasure

/-- The actual shifted relative past is included in the full original past. -/
theorem filtration_le [P.IsComplete] (t : ℝ≥0) : (D').filtration t ≤ D.filtration (a+t) := by
  rw [← InitialIntervalNoise.augment_initial_eq_filtration,
    ← InitialIntervalNoise.augment_initial_eq_filtration]
  exact (ShiftedIntervalSigma.augmented_le D a a.property t).trans
    (PAM.IndependenceCompletion.augment_mono
      (D.supportedSigma_mono measurableSet_Ioo measurableSet_Ioo
        (fun z hz ↦ ⟨a.property.trans_lt hz.1,hz.2⟩)))

/-- An actual interval Hilbert test translates to the same interval on the
absolute original clock, with its spatial test unchanged. -/
theorem shift_interval (u v : ℝ≥0) (h : H) :
    (S) (I u v h) = I (a+u) (a+v) h := by
  apply Lp.ext
  have hg := (ae_restrict_iff' measurableSet_Ioi).mp
    ((TemporalExtension.lag_preserving_original (a:ℝ) a.property).quasiMeasurePreserving.ae_eq_comp
      (ElementaryTemporalIntegral.interval_ae u v h))
  filter_upwards [TemporalExtension.shift_ae (a:ℝ) a.property (I u v h),
    ElementaryTemporalIntegral.interval_ae (a+u) (a+v) h, hg] with t hs ht hg
  change (S) (I u v h) t = _
  rw [hs,ht]
  have he : t-(a:ℝ) ∈ Ioc (u:ℝ) (v:ℝ) ↔ t ∈ Ioc ((a+u:ℝ≥0):ℝ) ((a+v:ℝ≥0):ℝ) := by
    simp only [mem_Ioc,NNReal.coe_add]
    constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  by_cases ha : t ∈ Ioi (a:ℝ)
  · rw [indicator_of_mem ha]
    have heq := hg ha
    change I u v h (t-a) = (Ioc (u:ℝ) (v:ℝ)).indicator (fun _ ↦ h) (t-a) at heq
    rw [heq]
    by_cases hmem : t-(a:ℝ) ∈ Ioc (u:ℝ) (v:ℝ)
    · rw [indicator_of_mem hmem,indicator_of_mem (he.mp hmem)]
    · rw [indicator_of_notMem hmem,indicator_of_notMem (he.not.mp hmem)]
  · have hn : t ∉ Ioc ((a+u:ℝ≥0):ℝ) ((a+v:ℝ≥0):ℝ) := by
      intro hm
      apply ha
      exact (le_add_of_nonneg_right u.property).trans_lt hm.1
    rw [indicator_of_notMem ha,indicator_of_notMem hn]

end BCCK.RestartNoiseShift
