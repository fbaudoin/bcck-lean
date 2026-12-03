module

public import BCCK.PositiveTimePiL2Equivalence
public import BCCK.HilbertTensorTransport
public import PAM.TensorTimePowerSurjective

/-! # Actual finite tensor realization on original positive-real time

Every completed temporal Hilbert tensor has an onto spatial-tensor-valued L²
realization on the original finite real positive-time measure. Pure tensors
retain their literal coordinate representatives, including scalar order zero.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.TemporalTensorRealization
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def equivalence (n : ℕ) : HilbertPower (TemporalNoise.Space H) n ≃ₗᵢ[ℝ]
    Lp (HilbertPower H n) 2 (PositiveTimePiL2Equivalence.realMeasure n) :=
  ((HilbertTensorTransport.completedEquivalence
    (PositiveTimeL2Equivalence.equivalence H).symm n).trans
    (PAM.TensorTimePower.equivalence H n)).trans
    (PositiveTimePiL2Equivalence.equivalence (HilbertPower H n) n)

theorem one_time_symm_ae (f : TemporalNoise.Space H) :
    (fun r : ℝ ↦ (PositiveTimeL2Equivalence.equivalence H).symm f r.toNNReal)
      =ᵐ[TemporalNoise.timeMeasure] f := by
  have he : PositiveTimeL2Equivalence.forward H
      ((PositiveTimeL2Equivalence.equivalence H).symm f) = f :=
    (PositiveTimeL2Equivalence.equivalence H).apply_symm_apply f
  have ha := Lp.coeFn_compMeasurePreserving
    ((PositiveTimeL2Equivalence.equivalence H).symm f)
    PositiveTimeL2Equivalence.measurePreserving_toNNReal
  change PositiveTimeL2Equivalence.forward H _ =ᵐ[_] _ at ha
  rw [he] at ha
  exact ha.symm

end BCCK.TemporalTensorRealization

namespace BCCK.TemporalTensorRealization
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem equivalence_pure_ae (n : ℕ) (f : Fin n → TemporalNoise.Space H) :
    equivalence H n (pureHilbert (TemporalNoise.Space H) f)
      =ᵐ[PositiveTimePiL2Equivalence.realMeasure n]
      (fun s ↦ pureHilbert H (fun i ↦ f i (s i))) := by
  let J := (PositiveTimeL2Equivalence.equivalence H).symm
  let g : Fin n → PAM.TensorTimePower.TimeSpace H := fun i ↦ J (f i)
  have he : HilbertTensorTransport.completedEquivalence J n
      (pureHilbert (TemporalNoise.Space H) f) =
      pureHilbert (PAM.TensorTimePower.TimeSpace H) g :=
    HilbertTensorTransport.completedMap_pure J.toLinearIsometry f
  have ha := (PositiveTimePiL2Equivalence.measurePreserving_toNN n).quasiMeasurePreserving
    |>.ae_eq_comp
    (PAM.TensorTimePower.realize_pure_ae_eq H n g)
  have hb := PositiveTimePiL2Equivalence.equivalence_ae (HilbertPower H n) n
    (PAM.TensorTimePower.realize H n
      (pureHilbert (PAM.TensorTimePower.TimeSpace H) g))
  have hc : ∀ᵐ s ∂PositiveTimePiL2Equivalence.realMeasure n,
      ∀ i : Fin n, g i ((s i).toNNReal) = f i (s i) :=
    Filter.eventually_all.mpr (fun i ↦
      (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin n ↦ TemporalNoise.timeMeasure) i).ae (one_time_symm_ae H (f i)))
  have hd : equivalence H n (pureHilbert (TemporalNoise.Space H) f) =
      PositiveTimePiL2Equivalence.equivalence (HilbertPower H n) n
        (PAM.TensorTimePower.realize H n
          (pureHilbert (PAM.TensorTimePower.TimeSpace H) g)) := by
    change PositiveTimePiL2Equivalence.equivalence _ n
      (PAM.TensorTimePower.equivalence H n
        (HilbertTensorTransport.completedEquivalence J n _)) = _
    rw [he]
    rfl
  rw [hd]
  filter_upwards [hb, ha, hc] with s hb ha hc
  simp only [Function.comp_apply] at ha
  exact hb.trans (ha.trans (congrArg (pureHilbert H) (funext hc)))

end BCCK.TemporalTensorRealization
