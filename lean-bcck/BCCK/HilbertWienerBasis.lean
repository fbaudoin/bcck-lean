module

public import BCCK.HilbertWienerTransport

/-! # Independence of the auxiliary deterministic Hilbert basis

The auxiliary spatial realization is the same actual finite-vector sum and
unit-mass covariance geometry for every basis. Only proposition-valued proof
data differ, so all these equalities are literal definitional equalities.
The original isonormal law and original sample space are never replaced.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.HilbertWienerBasis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι κ : Type*} (b : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (c : HilbertBasis κ ℝ (TemporalNoise.Space H))

omit [P.IsComplete] in
/-- The actual temporal equivalence is independent of any auxiliary basis or index set. -/
theorem temporalEquivalence_eq : GivenHilbertWienerFirst.temporalEquivalence D b =
    GivenHilbertWienerFirst.temporalEquivalence D c := rfl

omit [P.IsComplete] in
/-- Every actual full symmetric-power equivalence is independent of that auxiliary choice. -/
theorem kernelEquivalence_eq (n : ℕ) : HilbertWienerTransport.kernelEquivalence D b n =
    HilbertWienerTransport.kernelEquivalence D c n := rfl

/-- The actual original all-order Wiener maps are basis independent as continuous linear maps. -/
theorem integral_eq (n : ℕ) : HilbertWienerTransport.integral D b n =
    HilbertWienerTransport.integral D c n := rfl

end BCCK.HilbertWienerBasis
