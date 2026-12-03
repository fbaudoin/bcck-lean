module
public import BCCK.OriginalTemporalFubini
public import BCCK.ChronologicalRectangleIntegral

/-! # Actual original random temporal fields of chronological Itô rows

The original chronological predictable lift is read by the actual time/sample
Fubini equivalence. Literal rectangles retain their genuine temporal vector
and prior original multiple integral, including the scalar-zero prior order.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ChronologicalTemporalField
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- The actual original predictable chronological lift as a random original temporal vector. -/
def field (n : ℕ) : GivenChronologicalCreation.Kernel D basis (n + 1) →ₗᵢ[ℝ] Lp T 2 P :=
by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (OriginalTemporalFubini.equivalence (H := H) P).toLinearIsometry.comp
    ((GivenChronologicalCreation.Target D).subtypeₗᵢ.comp
      (GivenChronologicalCreation.lift D basis n))

/-- Actual original chronological rectangle fields retain their temporal and prior-chaos factors. -/
theorem field_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    field D basis n (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r) =
      PAM.ScalarTensorLp.row P
        (ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n))
        (MultipleWienerIntegral.integral D basis n (GivenChronologicalCreation.rectangle n r)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply (OriginalTemporalFubini.equivalence (H := H) P).symm.injective
  change (OriginalTemporalFubini.equivalence (H := H) P).symm
    ((OriginalTemporalFubini.equivalence (H := H) P)
      (GivenChronologicalCreation.lift D basis n
        (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r)).val) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply Lp.ext
  have ht := (Measure.quasiMeasurePreserving_fst
    (μ := PAM.HilbertStepEnergy.timeMeasure) (ν := P)).ae_eq_comp
      (PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae_eq_comp
        (ElementaryTemporalIntegral.interval_ae (r.left n) (r.right n) (r.site n)))
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := PAM.HilbertStepEnergy.timeMeasure) (ν := P)).ae_eq_comp
      (ChronologicalRectangleIntegral.multiple_rectangle_ae D basis n r)
  filter_upwards [GivenChronologicalCreation.lift_kernelRectangle_ae D basis n r,
    OriginalTemporalFubini.inverse_row_original_ae P
      (ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n))
      (MultipleWienerIntegral.integral D basis n (GivenChronologicalCreation.rectangle n r)),
    ht, hp] with q hl hr ht hp
  change ElementaryTemporalIntegral.interval (r.left n) (r.right n) (r.site n) (q.1 : ℝ) =
    (Ioc (r.left n : ℝ) (r.right n)).indicator (fun _ ↦ r.site n) (q.1 : ℝ) at ht
  change MultipleWienerIntegral.integral D basis n (GivenChronologicalCreation.rectangle n r) q.2 =
    PAM.OrderedWienerRectangles.word D.indexedNoise r.left r.right r.site n q.2 at hp
  rw [hl, hr, ht, hp]
  by_cases hq : q.1 ∈ Ioc (r.left n) (r.right n)
  · have hqr : (q.1 : ℝ) ∈ Ioc (r.left n : ℝ) (r.right n) := by exact_mod_cast hq
    simp only [indicator_of_mem hq, indicator_of_mem hqr]
  · have hqr : (q.1 : ℝ) ∉ Ioc (r.left n : ℝ) (r.right n) := by exact_mod_cast hq
    simp only [indicator_of_notMem hq, indicator_of_notMem hqr, smul_zero]

end BCCK.ChronologicalTemporalField
