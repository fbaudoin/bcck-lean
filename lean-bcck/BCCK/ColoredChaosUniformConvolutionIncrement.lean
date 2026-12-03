module
public import BCCK.ColoredChaosConvolutionIncrements
public import BCCK.ColoredChaosUniformWindow
public import BCCK.SourceColoredUniformStochasticIncrement

/-! # One increment constant for actual canonical colored stochastic convolutions -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace BCCK.ColoredChaosUniformConvolutionIncrement

def coefficient (γ r dw q c C κ W β θx θt : ℝ) (T : ℝ≥0) (p N : ℝ) : ℝ :=
  SourceColoredUniformStochasticIncrement.coefficient γ r dw q c C κ W θx θt T p
    (ColoredChaosUniformWindow.bound γ r C β p N T)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (k : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ k)
  (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c*t^(-r)*Real.exp (-(C*(dist x z^dw/t)^q)) ≤ k t x z)
  (hupper : ∀ t > 0, ∀ x z,
    k t x z ≤ C*t^(-r)*Real.exp (-(c*(dist x z^dw/t)^q)))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (κ W : ℝ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (β : ℝ)

local notation "Sob" => RieszSobolev.Sobolev μ γ k heat.measurable
local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper k r dw q c C hc hC hupper
local notation "MeasK" => RieszKernel.measurable γ k heat.measurable
local notation "F[" f ", " hf ", " hb ", " D ", " basis "]" =>
  ColoredChaosConvolutionIncrements.value μ k heat r dw q c C hc hC hupper
    γ hγ hγr hD f hf hb β D basis

include sdata hr hq hlower hW hw in
/-- One constant controls the original terminal stochastic convolutions for
every original isonormal noise and every bounded initial datum of norm at most `N`. -/
theorem moment_le (T : ℝ≥0) (θx θt : ℝ)
    (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
    (hax : -1 < 2*γ-r-2*κ*θx/dw) (hat : -1 < 2*γ-r-2*θt)
    (p : ℝ) (hp : 2 ≤ p) (N : ℝ) (hN : 0 ≤ N) :
    0 ≤ coefficient γ r dw q c C κ W β θx θt T p N ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete],
      ∀ (D : IsonormalData.Data Sob Ω P)
        {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space Sob)),
      ∀ (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ), lpNorm u₀ ∞ μ ≤ N →
      ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
        Integrable (fun ω ↦ |F[u₀,h₀,hb,D,basis] t x ω-F[u₀,h₀,hb,D,basis] s y ω| ^ p) P ∧
        (∫ ω, |F[u₀,h₀,hb,D,basis] t x ω-F[u₀,h₀,hb,D,basis] s y ω| ^ p ∂P) ≤
          coefficient γ r dw q c C κ W β θx θt T p N *
            (dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  let M := ColoredChaosUniformWindow.bound γ r C β p N T
  have hM := ColoredChaosUniformWindow.bound_nonneg γ r C β p N hN T
  obtain ⟨hK,hKbound⟩ := SourceColoredUniformStochasticIncrement.moment_le
    μ k heat r dw q c C hr hq hc hC hlower hupper sdata γ hγ hγr
    κ W θx θt hW hw hx hx1 ht ht1 hax hat T p M hp hM
  refine ⟨hK,?_⟩
  intro Ω mΩ P hComplete D ι basis u₀ h₀ hb hNorm s t hs hst htT x y
  let U := ColoredChaosConvolution.coefficient μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis
  let E := ColoredChaosConvolution.term μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis
  have hWindow := ColoredChaosUniformWindow.finite_window μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis T p hp N hNorm
  have hU := ColoredChaosConvolution.measurable_coefficient μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis
  have ha := ColoredChaosConvolution.adapted_coefficient μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis T
  exact hKbound MeasK rfl D basis U hU (fun s hs y ↦ (hWindow s hs y).1)
    (fun s hs y ↦ (hWindow s hs y).2) ha s t hs hst htT x y (E t x) (E s y) rfl rfl le_rfl le_rfl

end BCCK.ColoredChaosUniformConvolutionIncrement
