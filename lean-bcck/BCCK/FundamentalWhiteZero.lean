module
public import BCCK.FundamentalWhiteNorm
public import BCCK.WhiteSeparatedTensor
public import PAM.OrderedWienerScalarCompatibility

/-! # The genuine zeroth fundamental coefficient is the original heat kernel -/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalWhiteZero
open PAM.OrderedWienerTensor PAM.OrderedWienerFull

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "H" => WhiteNoiseSpace.Space μ
local notation "M" => WhiteHeatChainMeasure.tuple μ 0

/-- The scalar normalization occupies the true probability-normalized zero-fold tuple. -/
theorem scalar_ae (c : ℝ) :
    WhiteHeatTensor.equivalence μ 0 (scalarKernel H c).val =ᵐ[M] (fun _ ↦ c) := by
  let e := WhiteHeatTensor.equivalence μ 0
  have hu := WhiteSeparatedTensor.white_pure_ae μ 0 (fun i ↦ Fin.elim0 i)
  have hunit : pureHilbert H (fun i : Fin 0 ↦ Fin.elim0 i) = embedScalar H 1 := rfl
  rw [hunit] at hu
  have hs : embedScalar H c = c • embedScalar H 1 := by
    let i : Power H 0 →ₗᵢ[ℝ] HilbertPower H 0 := Completion.toComplₗᵢ
    have he : (ULift.up c : Power H 0) = c • (ULift.up 1 : Power H 0) := by
      change ULift.up c = ULift.up (c*1)
      rw [mul_one]
    change i (ULift.up c) = c • i (ULift.up 1)
    exact (congrArg i he).trans (i.map_smul c _)
  change e (embedScalar H c) =ᵐ[M] _
  rw [hs,map_smul]
  filter_upwards [hu,Lp.coeFn_smul c (e (embedScalar H 1))] with w hw hc
  rw [hc]
  change c * (e (embedScalar H 1) : (Fin 0 → ℝ × X) → ℝ) w = c
  rw [show (e (embedScalar H 1) : (Fin 0 → ℝ × X) → ℝ) w = 1 by simpa using hw,mul_one]

variable (p : ℝ → X → X → ℝ) (β : ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

/-- The degree-zero endpoint kernel is exactly the original deterministic heat kernel. -/
theorem kernel_zero (t : ℝ) (ht : 0 < t) (x y : X) :
    FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hU 0 t ht x y =
      scalarKernel H (p t x y) := by
  have hk := FundamentalWhiteTensor.kernel_ae μ p β heat r C hr hr1 hC hU 0 t ht x y
  have hF (w : Fin 0 → ℝ × X) : WhiteTensorAveraging.scalarAverage 0
      (FundamentalKernel.ordered p β t x y) w = p t x y := by
    unfold WhiteTensorAveraging.scalarAverage
    simp [FundamentalKernel.ordered_eq_chain p β y,WhiteHeatChainRecursion.chain]
  apply Subtype.ext
  apply (WhiteHeatTensor.equivalence μ 0).injective
  apply Lp.ext
  have hh : WhiteHeatTensor.equivalence μ 0
      (FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hU 0 t ht x y).val =ᵐ[M]
        (fun _ ↦ p t x y) := hk.mono (fun w hw ↦ hw.trans (hF w))
  exact hh.trans (scalar_ae μ (p t x y)).symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- The zeroth original Wiener integral is the deterministic heat kernel almost surely. -/
theorem integral_zero_ae (t : ℝ) (ht : 0 < t) (x y : X) :
    HilbertWienerTransport.integral D basis 0
      (FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hU 0 t ht x y) =ᵐ[P]
        (fun _ ↦ p t x y) := by
  rw [kernel_zero]
  exact HilbertWienerTransport.integral_zero_ae D basis _
end BCCK.FundamentalWhiteZero
