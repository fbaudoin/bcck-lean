module
public import BCCK.TemporalTensorRealization
public import BCCK.TemporalReflection

/-! # Actual tensor reflection in every original temporal slot -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal
noncomputable section
namespace BCCK.TemporalTupleReflection
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (s t : ℝ) (hs : 0 ≤ s)
local notation "V" => TemporalNoise.Space H
local notation "ν" => TemporalNoise.timeMeasure
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "E" => TemporalReflection.isometry (H := H) s t hs
local notation "F" => TemporalTensorRealization.equivalence H

def tuple (n : ℕ) (a : Fin n → ℝ) : Fin n → ℝ := fun i ↦ TemporalReflection.reflect s t (a i)

include hs in
theorem preserving (n : ℕ) : MeasurePreserving (tuple s t n) (TM n) (TM n) :=
  measurePreserving_pi (fun _ : Fin n ↦ ν) (fun _ : Fin n ↦ ν)
    (fun _ ↦ TemporalReflection.preserving s t hs)

/-- Completion of actual factorwise reflection reflects the original positive-time tuple. -/
theorem tensor (n : ℕ) (f : HilbertPower V n) :
    F n (HilbertTensorTransport.completedMap E n f) =
      Lp.compMeasurePreserving (tuple s t n) (preserving s t hs n) (F n f) := by
  let L := (F n).toLinearIsometry.toContinuousLinearMap.comp
    (HilbertTensorTransport.completedMap E n).toContinuousLinearMap
  let R := (Lp.compMeasurePreservingₗᵢ ℝ (tuple s t n)
    (preserving s t hs n)).toContinuousLinearMap.comp (F n).toLinearIsometry.toContinuousLinearMap
  have h : L = R := continuousLinearMap_ext_pure V L R (fun g ↦ by
    change F n (HilbertTensorTransport.completedMap E n (pureHilbert V g)) =
      Lp.compMeasurePreserving (tuple s t n) (preserving s t hs n) (F n (pureHilbert V g))
    rw [HilbertTensorTransport.completedMap_pure]
    have hL := TemporalTensorRealization.equivalence_pure_ae H n (fun i ↦ E (g i))
    have hR := (preserving s t hs n).quasiMeasurePreserving.ae_eq_comp
      (TemporalTensorRealization.equivalence_pure_ae H n g)
    have hC := Lp.coeFn_compMeasurePreserving (F n (pureHilbert V g)) (preserving s t hs n)
    have hE (i : Fin n) := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ ν) i).ae (TemporalReflection.isometry_ae s t hs (g i))
    apply Lp.ext
    filter_upwards [hL,hR,hC,ae_all_iff.mpr hE] with a hL hR hC hE
    exact hL.trans ((congrArg (pureHilbert H) (funext hE)).trans (hC.trans hR).symm))
  exact congrArg (fun l ↦ l f) h

end BCCK.TemporalTupleReflection
