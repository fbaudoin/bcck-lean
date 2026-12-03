module

public import BCCK.GivenGaussianChaosPairing
public import BCCK.WhiteSourceChaosSum
public import BCCK.ColoredSourceChaosSum
public import BCCK.ElementaryTemporalIntegral

/-! # The paper's Gaussian pairing series with its literal heat kernels -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceGaussianChaosPairing

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hC : 0 ≤ C) (β : ℝ) (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {ν : Measure Ω} [ν.IsComplete] {ι : Type*} (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)

section White

variable (hr : r < 1) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (ψ : X → ℝ) (hψ : MemLp ψ 2 μ)

local notation "d" => fun t ht x ↦ hu t ht x x
local notation "H" => ElementaryTemporalIntegral.interval 0 T (hψ.toLp ψ)
local notation "F" => WhiteSourceChaosSum.value μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb D basis (T : ℝ) hT x
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb (T : ℝ) hT x

/-- Pairing the original white solution with the original compensated test
gives the deterministic heat evolution plus the positive-order tensor sum. -/
theorem white :
    (∫ ω, F ω * PAM.GaussianWickExponential.hilbert D.isometry H ω ∂ν) =
      HeatInitialProfile.value μ p u₀ T x +
        ∑' n : ℕ, inner ℝ (K (n + 1))
          (PAM.WienerDiagonalTensor.diagonal (WhiteNoiseSpace.Space μ) (n + 1) H) := by
  rw [GivenGaussianChaosPairing.integral_eq D basis H K F
    (WhiteSourceChaosSum.hasSum_value μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C d hr hC β u₀ h₀ hb D basis T hT x),
    WhiteSourceChaosSum.expectation_value]

end White

section Colored

variable (α : ℝ) (hα : 0 < α) (hαr : 2 * α < r) (hD : 0 < 1 + 2 * α - r)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p k.measurable) Ω ν)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p k.measurable)))
  (ψ : RieszSobolev.TestSpace μ α p k.measurable)

local notation "S" => RieszSobolev.Sobolev μ α p k.measurable
local notation "H" => ElementaryTemporalIntegral.interval 0 T (RieszSobolev.embed μ α p k.measurable ψ)
local notation "F" => ColoredSourceChaosSum.value μ p k r C hu α hα hαr hC hD
  u₀ h₀ hb β D basis (T : ℝ) hT x
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu α hα hαr hC hD
  u₀ h₀ hb β (T : ℝ) hT x

/-- The same pairing identity holds in the original positive-order Riesz
Hilbert power, using the actual given colored noise. -/
theorem colored :
    (∫ ω, F ω * PAM.GaussianWickExponential.hilbert D.isometry H ω ∂ν) =
      HeatInitialProfile.value μ p u₀ T x +
        ∑' n : ℕ, inner ℝ (K (n + 1))
          (PAM.WienerDiagonalTensor.diagonal (TemporalNoise.Space S) (n + 1) H) := by
  rw [GivenGaussianChaosPairing.integral_eq D basis H K F
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu α hα hαr hC hD
      u₀ h₀ hb β D basis T hT x),
    ColoredSourceChaosSum.expectation_value μ p k r C hu α hα hαr hC hD u₀ h₀ hb β D basis T hT x]

end Colored
end BCCK.SourceGaussianChaosPairing
