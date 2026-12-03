module
public import BCCK.WhiteChronologicalRows
public import BCCK.PositiveTimeFieldPullback
/-! # Actual physical realization of original chronological time rows

Genuine nonnegative/positive-real time transport and original last-slot
product measure splitting define an isometry on completed deterministic
row classes. No row intertwining equation is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteTemporalRows
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "P" => WhiteHeatChainMeasure.tuple μ

/-- Literal last-time/space/prior-coordinate splitting of the original tuple. -/
def lastSplit (n : ℕ) : (Fin (n + 1) → ℝ × X) ≃ᵐ ℝ × (X × (Fin n → ℝ × X)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × X) (Fin.last n)).trans
    (MeasurableEquiv.prodAssoc (α := ℝ) (β := X) (γ := Fin n → ℝ × X))

/-- The split retains the actual last slot and original prefix coordinates. -/
theorem lastSplit_apply (n : ℕ) (w : Fin (n + 1) → ℝ × X) :
    lastSplit (X := X) n w = ((w (Fin.last n)).1,
      ((w (Fin.last n)).2, fun i ↦ w i.castSucc)) := by
  change ((w (Fin.last n)).1, ((w (Fin.last n)).2,
    fun i ↦ w ((Fin.last n).succAbove i))) = _
  simp only [Fin.succAbove_last]

/-- The split preserves exactly the original positive-time/spatial product measure. -/
theorem measurePreserving_lastSplit (n : ℕ) :
    MeasurePreserving (lastSplit (X := X) n) (P (n + 1))
      (TemporalNoise.timeMeasure.prod (μ.prod (P n))) :=
  (measurePreserving_prodAssoc TemporalNoise.timeMeasure μ (P n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ WhiteHeatChainMeasure.base μ)
      (Fin.last n))

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- The actual original row-value realization lifted to nonnegative-time L². -/
abbrev timeMap (n : ℕ) := PositiveTimeFieldRealization.timeMap
  (V := GivenChronologicalRows.Value D basis n) (Z := X × (Fin n → ℝ × X)) (μ.prod (P n))
  (WhiteChronologicalRows.value μ D basis n)

/-- The same row under genuine original positive-real-time transport. -/
abbrev positiveMap (n : ℕ) := PositiveTimeFieldRealization.positive
  (V := GivenChronologicalRows.Value D basis n) (Z := X × (Fin n → ℝ × X)) (μ.prod (P n))
  (WhiteChronologicalRows.value μ D basis n)

/-- Genuine scalar original time/space/prior realization of every deterministic row. -/
abbrev productMap (n : ℕ) := PositiveTimeFieldRealization.product
  (V := GivenChronologicalRows.Value D basis n) (Z := X × (Fin n → ℝ × X)) (μ.prod (P n))
  (WhiteChronologicalRows.value μ D basis n)

/-- Actual original next-order tuple realization, with no target row equation assumed. -/
abbrev physical (n : ℕ) := PositiveTimeFieldPullback.realization
  (V := GivenChronologicalRows.Value D basis n) (Z := X × (Fin n → ℝ × X))
  (μ.prod (P n)) (WhiteChronologicalRows.value μ D basis n) (P (n + 1))
  (lastSplit (X := X) n) (measurePreserving_lastSplit μ n)

/-- The unchanged original nonnegative-time finite interval row. -/
abbrev interval (n : ℕ) (a b : ℝ≥0) (v : GivenChronologicalRows.Value D basis n) :=
  PositiveTimeFieldRealization.interval a b v

/-- Actual original interval-row representative under the proved literal last-slot map. -/
abbrev physical_interval_ae (n : ℕ) (a b : ℝ≥0) (v : GivenChronologicalRows.Value D basis n) :=
  PositiveTimeFieldPullback.interval_ae
    (V := GivenChronologicalRows.Value D basis n) (Z := X × (Fin n → ℝ × X))
    (μ.prod (P n)) (WhiteChronologicalRows.value μ D basis n) (P (n + 1))
    (lastSplit (X := X) n) (measurePreserving_lastSplit μ n) a b v

end BCCK.WhiteTemporalRows
