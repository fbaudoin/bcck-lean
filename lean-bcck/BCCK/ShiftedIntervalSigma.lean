module
public import BCCK.IsonormalTimeTransport

/-! # The exact shifted original noise information on its actual interval -/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.ShiftedIntervalSigma

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

theorem raw_le (a : ℝ) (ha : 0 ≤ a) (T : ℝ) :
    (IsonormalTimeTransport.data D (TemporalExtension.shift a ha)).supportedSigma (Ioo 0 T) ≤
      D.supportedSigma (Ioo a (a+T)) := by
  unfold IsonormalData.Data.supportedSigma
  apply iSup_le
  intro f
  exact (IsonormalTimeTransport.measurable_shift D a ha T f f.property).comap_le

theorem augmented_le (a : ℝ) (ha : 0 ≤ a) (T : ℝ) :
    PAM.IndependenceCompletion.augment
      ((IsonormalTimeTransport.data D (TemporalExtension.shift a ha)).supportedSigma (Ioo 0 T)) P ≤
    PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a (a+T))) P :=
  PAM.IndependenceCompletion.augment_mono (μ := P) (raw_le D a ha T)

end BCCK.ShiftedIntervalSigma
