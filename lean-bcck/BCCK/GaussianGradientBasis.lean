module
public import BCCK.HilbertWienerBasis
public import BCCK.GaussianGradientDomain
public import BCCK.GaussianDivergence

/-! # Independence of the actual closed Gaussian gradient from auxiliary bases

The existing HilbertWienerBasis theorem already proves basis independence of
the actual original symmetric Wiener maps. The subsequent finite gradient,
closed graph, actual adjoint and coefficient constructions retain that same
basis-free original data; auxiliary bases occur only in proposition-valued
proof fields. No conventional smooth-cylinder identification is inferred.
-/

@[expose] public section
open MeasureTheory
noncomputable section
namespace BCCK.GaussianGradientBasis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι κ : Type*} (b : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (c : HilbertBasis κ ℝ (TemporalNoise.Space H))

/-- Actual retained-slot maps do not depend on the auxiliary Hilbert basis or its index set. -/
theorem firstSlot_eq (n : ℕ) : WienerChaosGradient.firstSlot D b n =
    WienerChaosGradient.firstSlot D c n := rfl

/-- Every original completed symmetric gradient component is basis independent. -/
theorem component_eq (n : ℕ) : WienerChaosGradient.component D b n =
    WienerChaosGradient.component D c n := rfl

/-- The genuine original finite coefficient integral is the same linear map for every basis. -/
theorem finite_integral_eq : FiniteWienerPolynomials.integral D b =
    FiniteWienerPolynomials.integral D c := rfl

/-- The original finite polynomial gradient is the same actual linear map for every basis. -/
theorem finite_gradient_eq : FiniteWienerPolynomials.gradient D b =
    FiniteWienerPolynomials.gradient D c := rfl

/-- The true finite partial derivative, including its domain, is basis independent. -/
theorem derivative_eq : FiniteWienerPolynomials.derivative D b =
    FiniteWienerPolynomials.derivative D c := rfl

/-- Actual graph closure and its entire weighted domain retain the same original operator. -/
theorem closedGradient_eq : GaussianDivergence.closedGradient D b =
    GaussianDivergence.closedGradient D c := rfl

/-- The genuine adjoint/divergence and its entire domain retain the same original operator. -/
theorem divergence_eq : GaussianDivergence.divergence D b =
    GaussianDivergence.divergence D c := rfl

/-- Actual bounded original coefficient extraction is independent of every auxiliary basis. -/
theorem coefficient_eq (n : ℕ) : GaussianChaosCoefficients.coefficient D b n =
    GaussianChaosCoefficients.coefficient D c n := rfl

end BCCK.GaussianGradientBasis
