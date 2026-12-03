module
public import BCCK.ColoredChaosConvolution
public import BCCK.SourceColoredStochasticIncrement

/-! # Actual stochastic increment moments for the original colored heat-chaos convolution -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.ColoredChaosConvolutionIncrements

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
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ k heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ k heat.measurable)))

local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper k r dw q c C hc hC hupper
local notation "U" => ColoredChaosConvolution.coefficient μ k heat r C ub γ hγ hγr hC.le hD u₀ h₀ hb β D basis
local notation "E" => ColoredChaosConvolution.term μ k heat r C ub γ hγ hγr hC.le hD u₀ h₀ hb β D basis
local notation "MeasK" => RieszKernel.measurable γ k heat.measurable

/-- The actual selected terminal stochastic convolution value. -/
def value (t : ℝ≥0) (x : X) : Ω → ℝ := ColoredScalarTerms.value basis (E t x)

local notation "F" => value μ k heat r dw q c C hc hC hupper γ hγ hγr hD u₀ h₀ hb β D basis

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
include sdata hr hq hlower hW hw in
/-- All real orders of the actual colored convolution have the source stochastic increment bound. -/
theorem moment_le (T : ℝ≥0) (θx θt : ℝ)
    (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
    (hax : -1 < 2*γ-r-2*κ*θx/dw) (hat : -1 < 2*γ-r-2*θt) (p : ℝ) (hp : 2 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
      Integrable (fun ω ↦ |F t x ω-F s y ω| ^ p) P ∧
      (∫ ω, |F t x ω-F s y ω| ^ p ∂P) ≤
        K*(dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  obtain ⟨M,hM,hWindow⟩ := ColoredChaosConvolution.finite_window μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis T p hp
  have hU := ColoredChaosConvolution.measurable_coefficient μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis
  have ha := ColoredChaosConvolution.adapted_coefficient μ k heat r C ub γ hγ hγr hC.le hD
    u₀ h₀ hb β D basis T
  obtain ⟨K,hK,hKbound⟩ := SourceColoredStochasticIncrement.moment_le μ k heat r dw q c C
    hr hq hc hC hlower hupper sdata γ hγ hγr κ W θx θt hW hw hx hx1 ht ht1 hax hat MeasK rfl
    D basis T U hU p M hp hM (fun s hs y ↦ (hWindow s hs y).1) (fun s hs y ↦ (hWindow s hs y).2) ha
  refine ⟨K,hK,?_⟩
  intro s t hs hst htT x y
  exact hKbound s t hs hst htT x y (E t x) (E s y) rfl rfl le_rfl le_rfl

end BCCK.ColoredChaosConvolutionIncrements
