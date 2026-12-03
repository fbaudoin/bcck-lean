module
public import BCCK.PositiveTimeFieldRealization

/-! # Actual measure-preserving reading of realized positive-time fields -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.PositiveTimeFieldPullback
variable {V Z A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Z] [MeasurableSpace A]
  (η : Measure Z) [SigmaFinite η] (J : V →ₗᵢ[ℝ] Lp ℝ 2 η)
  (ρ : Measure A) (e : A → ℝ × Z)
  (he : MeasurePreserving e ρ (TemporalNoise.timeMeasure.prod η))

/-- Genuine scalar realization along the actual measure-preserving coordinate map. -/
def realization : Lp V 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ] Lp ℝ 2 ρ :=
  (Lp.compMeasurePreservingₗᵢ ℝ e he).comp (PositiveTimeFieldRealization.product η J)

/-- Literal actual scalar representative of every original interval row. -/
theorem interval_ae (a b : ℝ≥0) (v : V) :
    realization η J ρ e he (PositiveTimeFieldRealization.interval a b v) =ᵐ[ρ]
      (fun w ↦ (Ioc (a : ℝ) (b : ℝ)).indicator (fun _ ↦ J v (e w).2) (e w).1) := by
  have hp := PositiveTimeFieldRealization.product_interval_ae η J a b v
  have h := he.quasiMeasurePreserving.ae_eq_comp hp
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (PositiveTimeFieldRealization.product η J (PositiveTimeFieldRealization.interval a b v)) he, h]
      with w hw hh
  exact hw.trans hh

/-- Actual reading of every realized row retains its original positive-time product representative. -/
theorem realization_ae (f : Lp V 2 PAM.HilbertStepEnergy.timeMeasure) :
    realization η J ρ e he f =ᵐ[ρ]
      (fun w ↦ PositiveTimeFieldRealization.product η J f (e w)) :=
  Lp.coeFn_compMeasurePreserving _ he

end BCCK.PositiveTimeFieldPullback
