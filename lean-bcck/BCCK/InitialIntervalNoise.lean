module
public import BCCK.OriginalIntervalIndependence

/-! # The original initial-interval sigma algebra and source past coincide -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.InitialIntervalNoise

theorem ae_initial_support (t : ℝ) :
    Ioo (0:ℝ) t =ᵐ[TemporalNoise.timeMeasure] Iic t := by
  have hne : ∀ᵐ a : ℝ ∂volume, a ≠ t := by
    rw [ae_iff]
    simp only [Ne,not_not,ofPred_eq_eq_singleton,measure_singleton]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0:ℝ))),
    ae_restrict_of_ae hne] with a ha hat
  change (0 < a ∧ a < t) = (a ≤ t)
  exact propext ⟨fun h ↦ h.2.le,fun h ↦ ⟨ha,lt_of_le_of_ne h hat⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem supported_eq (t : ℝ) :
    TemporalNoise.supported (H := H) (Ioo 0 t) = TemporalNoise.supported (H := H) (Iic t) := by
  ext f
  rw [TemporalNoise.mem_supported_iff _ measurableSet_Ioo,
    TemporalNoise.mem_supported_iff _ measurableSet_Iic]
  have h := ae_initial_support t
  exact (by
    have h' : ∀ᵐ a ∂TemporalNoise.timeMeasure,
        (a ∉ Ioo (0:ℝ) t → f a = 0) = (a ∉ Iic t → f a = 0) := by
      filter_upwards [h] with a ha
      change (a ∈ Ioo (0:ℝ) t) = (a ∈ Iic t) at ha
      rw [ha]
    constructor
    · intro hf
      filter_upwards [hf,h'] with a hf ha
      exact ha ▸ hf
    · intro hf
      filter_upwards [hf,h'] with a hf ha
      exact ha.symm ▸ hf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P)

theorem supportedSigma_eq (t : ℝ) :
    D.supportedSigma (Ioo 0 t) = D.supportedSigma (Iic t) := by
  unfold IsonormalData.Data.supportedSigma
  rw [supported_eq]

variable [P.IsComplete]

theorem augment_initial_eq_filtration (t : ℝ≥0) :
    PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo 0 (t:ℝ))) P = D.filtration t := by
  rw [supportedSigma_eq]
  rfl

end BCCK.InitialIntervalNoise
