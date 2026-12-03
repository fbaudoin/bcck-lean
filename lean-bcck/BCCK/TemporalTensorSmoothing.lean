module

public import BCCK.TemporalTensorRealization
public import BCCK.TemporalContractionLift
public import BCCK.TensorContractionPower

/-! # Literal temporal sections of actual slotwise tensor smoothing -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.TemporalTensorSmoothing
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (S : H →L[ℝ] H)
local notation "T" => TemporalNoise.Space H
local notation "P" => PositiveTimePiL2Equivalence.realMeasure
local notation "E" => TemporalTensorRealization.equivalence H

local instance two_ge_one : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def action (n : ℕ) : Lp (HilbertPower H n) 2 (P n) →L[ℝ] Lp (HilbertPower H n) 2 (P n) :=
  (TensorContractionPower.operator S n).compLpL 2 (P n)

theorem action_ae (n : ℕ) (f : Lp (HilbertPower H n) 2 (P n)) :
    action S n f =ᵐ[P n] fun a ↦ TensorContractionPower.operator S n (f a) :=
  ContinuousLinearMap.coeFn_compLp' (TensorContractionPower.operator S n) f

theorem equiv_pure (n : ℕ) (f : Fin n → T) :
    E n (TensorContractionPower.operator (TemporalContractionLift.operator S) n (pureHilbert T f)) =
      action S n (E n (pureHilbert T f)) := by
  rw [TensorContractionPower.operator_pure]
  let g (i : Fin n) := TemporalContractionLift.operator S (f i)
  have he : ∀ᵐ a ∂P n, ∀ i : Fin n, g i (a i) = S (f i (a i)) := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ TemporalNoise.timeMeasure) i).ae
        (TemporalContractionLift.operator_ae S (f i))
  apply Lp.ext
  filter_upwards [TemporalTensorRealization.equivalence_pure_ae H n g,
    TemporalTensorRealization.equivalence_pure_ae H n f,
    action_ae S n (E n (pureHilbert T f)), he] with a hg hf ha he
  rw [hg, ha, hf, TensorContractionPower.operator_pure]
  exact congrArg (pureHilbert H) (funext he)

theorem equiv (n : ℕ) (f : HilbertPower T n) :
    E n (TensorContractionPower.operator (TemporalContractionLift.operator S) n f) =
      action S n (E n f) := by
  have he := continuousLinearMap_ext_pure T
    ((E n).toLinearIsometry.toContinuousLinearMap.comp
      (TensorContractionPower.operator (TemporalContractionLift.operator S) n))
    ((action S n).comp (E n).toLinearIsometry.toContinuousLinearMap)
      (equiv_pure S n)
  exact congrArg (fun L ↦ L f) he

end BCCK.TemporalTensorSmoothing
