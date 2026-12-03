module
public import BCCK.GivenRowRectangles
public import BCCK.WhiteTemporalRows
public import BCCK.NormedTimeRowRealization

/-! # Typed physical naturality of original chronological rectangle rows

The actual row identity is transported through a typed map before white
specialization. The scalar physical reading is the independently constructed
original-measure isometry; no target tensor or heat-row equation is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRectanglePhysical
section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data H Ω Q) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Every typed map preserves the PROVED actual original chronological rectangle-row identity. -/
theorem map_row {Y : Type*} (n : ℕ)
    (L : Lp (GivenChronologicalRows.Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure → Y)
    (r : PAM.OrderedWienerCompletion.Rectangle H) :
    L (GivenChronologicalRows.row D basis n
      (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r)) =
      L (PositiveTimeFieldRealization.interval (r.left n) (r.right n)
        (GivenRowRectangles.rectangleValue D basis n r)) :=
  congrArg L (GivenRowRectangles.row_rectangle D basis n r)

/-- A proved interval representative gives the actual original row representative
under any typed reading. -/
theorem map_row_ae {A : Type*} [MeasurableSpace A] (ρ : Measure A) (n : ℕ)
    (L : Lp (GivenChronologicalRows.Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure → Lp ℝ 2 ρ)
    (r : PAM.OrderedWienerCompletion.Rectangle H) {F : A → ℝ}
    (h : L (PositiveTimeFieldRealization.interval (r.left n) (r.right n)
      (GivenRowRectangles.rectangleValue D basis n r)) =ᵐ[ρ] F) :
    L (GivenChronologicalRows.row D basis n
      (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r)) =ᵐ[ρ] F := by
  rw [map_row D basis n L r]
  exact h
/-- Independently constructed physical reading of every actual original rectangle row. -/
theorem read_row_ae {Z A : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    (η : Measure Z) [SigmaFinite η] (ρ : Measure A) (n : ℕ)
    (J : GivenChronologicalRows.Value D basis n →ₗᵢ[ℝ] Lp ℝ 2 η)
    (e : A → ℝ × Z) (he : MeasurePreserving e ρ (TemporalNoise.timeMeasure.prod η))
    (r : PAM.OrderedWienerCompletion.Rectangle H) :
    NormedTimeRowRealization.read η J ρ e he
      (GivenChronologicalRows.row D basis n
        (GivenChronologicalCreation.kernelRectangle D basis (n + 1) r)) =ᵐ[ρ]
      (fun w ↦ (Set.Ioc (r.left n : ℝ) (r.right n : ℝ)).indicator
        (fun _ ↦ J (GivenRowRectangles.rectangleValue D basis n r) (e w).2) (e w).1) := by
  apply map_row_ae D basis ρ n
    (fun f ↦ NormedTimeRowRealization.read η J ρ e he f) r
  simpa only [NormedTimeRowRealization.interval, PositiveTimeFieldRealization.interval] using
    (NormedTimeRowRealization.read_interval_ae
      (V := GivenChronologicalRows.Value D basis n) η J ρ e he (r.left n) (r.right n)
      (GivenRowRectangles.rectangleValue D basis n r))

end Generic

section White
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- The actual original scalar last-slot reading, with the supplied canonical value module. -/
def realization (n : ℕ) :
    Lp (GivenChronologicalRows.Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ]
      Lp ℝ 2 (WhiteHeatChainMeasure.tuple μ (n + 1)) :=
  NormedTimeRowRealization.read
    (V := GivenChronologicalRows.Value D basis n) (Z := X × (Fin n → ℝ × X))
    (μ.prod (WhiteHeatChainMeasure.tuple μ n)) (WhiteChronologicalRows.value μ D basis n)
    (WhiteHeatChainMeasure.tuple μ (n + 1)) (WhiteTemporalRows.lastSplit (X := X) n)
    (WhiteTemporalRows.measurePreserving_lastSplit μ n)

/-- Actual scalar physical representative of the original white chronological rectangle row. -/
abbrev physical_row_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle (Lp ℝ 2 μ)) :=
  read_row_ae D basis (μ.prod (WhiteHeatChainMeasure.tuple μ n))
    (WhiteHeatChainMeasure.tuple μ (n + 1)) n
    (WhiteChronologicalRows.value μ D basis n) (WhiteTemporalRows.lastSplit (X := X) n)
    (WhiteTemporalRows.measurePreserving_lastSplit μ n) r
end White
end BCCK.WhiteRectanglePhysical
