module
public import BCCK.HilbertIntegrandFubini
public import BCCK.PositiveTimeL2Equivalence
public import BCCK.HilbertLpTransport

/-! # Original time/sample Hilbert integrands as random temporal vectors

The actual time/sample Fubini equivalence and genuine NNReal/positive-real
transport identify the original product L² with random original temporal
Hilbert vectors. Pure rows retain their unchanged sample and time factors.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.OriginalTemporalFubini
variable {Ω H : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual onto original product/time/sample correspondence, with no target separability. -/
def equivalence : Lp H 2 (PAM.HilbertStepEnergy.timeMeasure.prod P) ≃ₗᵢ[ℝ]
    Lp (TemporalNoise.Space H) 2 P :=
  (HilbertIntegrandFubini.equivalence (H := H) PAM.HilbertStepEnergy.timeMeasure P).symm.trans
    (HilbertLpTransport.equivalence P (PositiveTimeL2Equivalence.equivalence H))

omit [SigmaFinite P] in
/-- Genuine pointwise Hilbert transport retains every original scalar-times-vector random row. -/
theorem transport_row {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : E ≃ₗᵢ[ℝ] F) (v : E) (g : Lp ℝ 2 P) :
    HilbertLpTransport.equivalence P J (PAM.ScalarTensorLp.row P v g) =
      PAM.ScalarTensorLp.row P (J v) g := by
  apply Lp.ext
  filter_upwards [HilbertLpTransport.equivalence_ae P J (PAM.ScalarTensorLp.row P v g),
    PAM.ScalarTensorLp.row_ae_eq P v g, PAM.ScalarTensorLp.row_ae_eq P (J v) g]
      with ω ht hr hs
  rw [ht, hr, hs, map_smul]

omit [SigmaFinite P] in
/-- The actual inverse pointwise transport is the actual transport by the inverse isometry. -/
theorem transport_inverse {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : E ≃ₗᵢ[ℝ] F) (g : Lp F 2 P) :
    (HilbertLpTransport.equivalence P J).symm g = HilbertLpTransport.equivalence P J.symm g := by
  apply (HilbertLpTransport.equivalence P J).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (HilbertLpTransport.inverse P J.symm g).symm

/-- Original product fields built from actual time/sample factors keep those factors exactly. -/
theorem equivalence_row (f : Lp H 2 PAM.HilbertStepEnergy.timeMeasure) (g : Lp ℝ 2 P) :
    equivalence (H := H) P
      (HilbertIntegrandFubini.equivalence (H := H) PAM.HilbertStepEnergy.timeMeasure P
        (PAM.ScalarTensorLp.row P f g)) =
      PAM.ScalarTensorLp.row P (PositiveTimeL2Equivalence.forward H f) g := by
  change HilbertLpTransport.equivalence P (PositiveTimeL2Equivalence.equivalence H)
    ((HilbertIntegrandFubini.equivalence (H := H) PAM.HilbertStepEnergy.timeMeasure P).symm
      ((HilbertIntegrandFubini.equivalence (H := H) PAM.HilbertStepEnergy.timeMeasure P)
        (PAM.ScalarTensorLp.row P f g))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, transport_row]
  rfl

/-- The inverse correspondence gives the literal original time/sample pure row representative. -/
theorem inverse_row_ae (f : TemporalNoise.Space H) (g : Lp ℝ 2 P) :
    (equivalence (H := H) P).symm (PAM.ScalarTensorLp.row P f g) =ᵐ[
      PAM.HilbertStepEnergy.timeMeasure.prod P]
      (fun q ↦ g q.2 • ((PositiveTimeL2Equivalence.equivalence H).symm f) q.1) := by
  change HilbertIntegrandFubini.equivalence (H := H) PAM.HilbertStepEnergy.timeMeasure P
    ((HilbertLpTransport.equivalence P (PositiveTimeL2Equivalence.equivalence H)).symm
      (PAM.ScalarTensorLp.row P f g)) =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P] _
  rw [transport_inverse]
  rw [transport_row]
  exact HilbertIntegrandFubini.equivalence_row_ae PAM.HilbertStepEnergy.timeMeasure P _ g

omit [CompleteSpace H] in
/-- Actual inverse time transport is the unchanged original NNReal reading. -/
theorem inverse_time (f : TemporalNoise.Space H) :
    (PositiveTimeL2Equivalence.equivalence H).symm f = PositiveTimeL2Equivalence.backward H f := by
  apply (PositiveTimeL2Equivalence.equivalence H).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (PositiveTimeL2Equivalence.forward_backward H f).symm

/-- Inverse pure fields retain literal ORIGINAL positive-real-time and sample representatives. -/
theorem inverse_row_original_ae (f : TemporalNoise.Space H) (g : Lp ℝ 2 P) :
    (equivalence (H := H) P).symm (PAM.ScalarTensorLp.row P f g) =ᵐ[
      PAM.HilbertStepEnergy.timeMeasure.prod P] (fun q ↦ g q.2 • f (q.1 : ℝ)) := by
  have h := inverse_row_ae P f g
  rw [inverse_time] at h
  have ht := (Measure.quasiMeasurePreserving_fst
    (μ := PAM.HilbertStepEnergy.timeMeasure) (ν := P)).ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f PositiveTimeL2Equivalence.measurePreserving_coe)
  filter_upwards [h, ht] with q hq htq
  exact hq.trans (congrArg (fun v : H ↦ g q.2 • v) htq)

end BCCK.OriginalTemporalFubini
