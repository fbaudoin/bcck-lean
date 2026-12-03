module

public import BCCK.GivenWickKernelAverage

/-! # The scalar kernel of a genuine Wick average is the original mean weight -/

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BCCK.GivenWickScalarKernel

variable {H A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace A] (ν : Measure A)
  (directions : A → TemporalNoise.Space H) (f : A → ℝ)

theorem kernel_zero (hf : Integrable f ν) :
    GivenWickKernelAverage.kernel ν directions f 0 =
      PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) (∫ a, f a ∂ν) := by
  let v := PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) 1
  let L : ℝ →L[ℝ] HilbertWienerTransport.Kernel H 0 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight v
  rw [HilbertWienerTransport.scalarKernel_smul]
  change GivenWickKernelAverage.kernel ν directions f 0 = L (∫ a, f a ∂ν)
  rw [← L.integral_comp_comm hf]
  unfold GivenWickKernelAverage.kernel
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  simp only [GivenWickKernelAverage.weighted, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    PAM.WienerDiagonalTensor.diagonal_zero]
  rfl

end BCCK.GivenWickScalarKernel
