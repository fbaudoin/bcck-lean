module
public import BCCK.GivenRowRectangles

/-! # Actual original white chronological rectangle rows

The proved arbitrary-Hilbert rectangle-row identity is instantiated on the
original white spatial L², retaining its actual completed factors and
original nonnegative-time interval. The full scalar physical next-order
tensor diagram and literal stochastic heat recursion remain separate.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRowRectangles

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
local notation "H" => Lp ℝ 2 μ

/-- The actual original last spatial vector and prior chronological kernel value. -/
abbrev rectangleValue (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :=
  GivenRowRectangles.rectangleValue D basis n r

/-- Proved original completed value transport on the SAME given white noise and law. -/
abbrev valueEquivalence_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :=
  GivenRowRectangles.valueEquivalence_rectangle D basis n r

/-- The actual deterministic original white row of every literal chronological rectangle. -/
abbrev row_rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :=
  GivenRowRectangles.row_rectangle D basis n r

end BCCK.WhiteRowRectangles
