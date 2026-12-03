module
public import BCCK.WienerIsometryTransport
public import BCCK.MultipleWienerIntegral

/-! # Original Wiener isometry transport on the full completed tensor power -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct
noncomputable section
namespace BCCK.WienerIsometryFullTransport
open PAM.OrderedWienerTensor

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)
local notation "T" => TemporalNoise.Space H

/-- The actual original full-test multiple Wiener integral commutes with every temporal isometry. -/
theorem integral (n : ℕ) (f : HilbertPower T n) :
    MultipleWienerIntegral.integral (IsonormalTimeTransport.data D e) basis n f =
      MultipleWienerIntegral.integral D basis n (HilbertTensorTransport.completedMap e n f) := by
  change HilbertWienerTransport.integral (IsonormalTimeTransport.data D e) basis n
      (HilbertSymmetrization.projection T n f) =
    HilbertWienerTransport.integral D basis n
      (HilbertSymmetrization.projection T n (HilbertTensorTransport.completedMap e n f))
  rw [WienerIsometryTransport.integral D basis e n]
  congr 1
  apply Subtype.ext
  exact HilbertTensorTransport.completedMap_average e n f

end BCCK.WienerIsometryFullTransport
