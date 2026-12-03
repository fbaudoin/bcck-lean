module

public import BCCK.WhiteHeatChainMeasure
public import BCCK.PositiveTimePiL2Equivalence
public import BCCK.ChronologicalTimes

/-! # Literal separation of the original finite white time-space product measure -/

@[expose] public section
open MeasureTheory Filter Set
noncomputable section
namespace BCCK.WhiteTupleMeasureSplit

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

def split (n : ℕ) : (Fin n → ℝ × X) ≃ᵐ (Fin n → ℝ) × (Fin n → X) :=
  MeasurableEquiv.arrowProdEquivProdArrow ℝ X (Fin n)

theorem split_apply (n : ℕ) (w : Fin n → ℝ × X) :
    split (X := X) n w = (fun i ↦ (w i).1, fun i ↦ (w i).2) := rfl

theorem split_symm_apply (n : ℕ) (s : Fin n → ℝ) (x : Fin n → X) :
    (split (X := X) n).symm (s,x) = fun i ↦ (s i,x i) := rfl

theorem measurePreserving_split (n : ℕ) : MeasurePreserving (split (X := X) n) (P n)
    ((TM n).prod (PX n)) := by
  let : SigmaFinite TemporalNoise.timeMeasure :=
    inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
  exact measurePreserving_arrowProdEquivProdArrow ℝ X (Fin n)
    (fun _ ↦ TemporalNoise.timeMeasure) (fun _ ↦ μ)

omit μ [SigmaFinite μ] in
theorem ae_distinct_separated_times (n : ℕ) :
    ∀ᵐ t : Fin n → ℝ ∂TM n, Function.Injective t := by
  have hle : TM n ≤ Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) := by
    rw [show TM n = (Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))).restrict
        (univ.pi fun _ : Fin n ↦ Ioi (0 : ℝ)) from
      (Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ))
        (fun _ : Fin n ↦ Ioi (0 : ℝ))).symm]
    exact Measure.restrict_le_self
  apply ae_mono hle
  cases n with
  | zero => exact Eventually.of_forall (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  | succ n => exact ChronologicalTimes.ae_injective n

theorem ae_distinct_times (n : ℕ) :
    ∀ᵐ w : Fin n → ℝ × X ∂P n, Function.Injective (fun i ↦ (w i).1) :=
  ((Measure.quasiMeasurePreserving_fst (μ := TM n) (ν := PX n)).comp
    (measurePreserving_split μ n).quasiMeasurePreserving).ae (ae_distinct_separated_times n)

end BCCK.WhiteTupleMeasureSplit
