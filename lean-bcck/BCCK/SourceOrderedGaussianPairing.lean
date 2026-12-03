module

public import BCCK.SourceGaussianChaosPairing
public import BCCK.WienerDivergenceCreation
public import BCCK.WhiteTensorAveraging

/-! # Restriction of the original Gaussian pairings to ordered times -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceOrderedGaussianPairing

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hC : 0 ≤ C) (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)

section White

variable (hr : r < 1) (ψ : X → ℝ) (hψ : MemLp ψ 2 μ)

local notation "d" => fun t ht x ↦ hu t ht x x
local notation "H" => ElementaryTemporalIntegral.interval 0 T (hψ.toLp ψ)
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb (T : ℝ) hT x
local notation "O" => WhiteHeatKernelSource.orderedTensor μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb

/-- The exact white (1/k!) symmetrization drops out against the diagonal
test. The remaining tensor is the literal heat chain supported on ordered times. -/
theorem white (n : ℕ) :
    inner ℝ (K (n + 1))
      (PAM.WienerDiagonalTensor.diagonal (WhiteNoiseSpace.Space μ) (n + 1) H) =
    inner ℝ (O n T hT x)
      (PAM.WienerDiagonalTensor.diagonal (WhiteNoiseSpace.Space μ) (n + 1) H).val := by
  let g := PAM.WienerDiagonalTensor.diagonal (WhiteNoiseSpace.Space μ) (n + 1) H
  change inner ℝ (K (n + 1)).val g.val = inner ℝ (O n T hT x) g.val
  change inner ℝ (WhiteHeatKernelSource.kernelTensor μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C d hr hC β u₀ h₀ hb n T hT x).val g.val = _
  rw [WhiteTensorAveraging.Source.kernel_eq_average_ordered]
  exact WienerDivergenceCreation.inner_average_fixed (n + 1) (O n T hT x) g

end White

section Colored

variable (α : ℝ) (hα : 0 < α) (hαr : 2 * α < r) (hD : 0 < 1 + 2 * α - r)
  (ψ : RieszSobolev.TestSpace μ α p k.measurable)

local notation "S" => RieszSobolev.Sobolev μ α p k.measurable
local notation "H" => ElementaryTemporalIntegral.interval 0 T (RieszSobolev.embed μ α p k.measurable ψ)
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu α hα hαr hC hD
  u₀ h₀ hb β (T : ℝ) hT x
local notation "O" => ColoredHeatTensor.tensor μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu α hα hαr hC hD u₀ h₀ hb β

/-- The same cancellation holds for the actual colored heat chain and the
diagonal tensor of the original Riesz test. -/
theorem colored (n : ℕ) :
    inner ℝ (K (n + 1))
      (PAM.WienerDiagonalTensor.diagonal (TemporalNoise.Space S) (n + 1) H) =
    inner ℝ (O (n + 1) T hT x)
      (PAM.WienerDiagonalTensor.diagonal (TemporalNoise.Space S) (n + 1) H).val := by
  let g := PAM.WienerDiagonalTensor.diagonal (TemporalNoise.Space S) (n + 1) H
  change inner ℝ (K (n + 1)).val g.val = inner ℝ (O (n + 1) T hT x) g.val
  change inner ℝ (ColoredHeatKernel.tensor μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu α hα hαr hC hD u₀ h₀ hb β n T hT x) g.val = _
  rw [ColoredHeatKernelSymmetry.kernel_eq_average]
  exact WienerDivergenceCreation.inner_average_fixed (n + 1) (O (n + 1) T hT x) g

end Colored
end BCCK.SourceOrderedGaussianPairing
