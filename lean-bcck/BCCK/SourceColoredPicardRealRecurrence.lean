module
public import BCCK.ColoredPicardRealRecurrence
public import BCCK.SourceColoredPicardMeasurability

/-! # The ordinary real Volterra recurrence of the original canonical colored coefficients -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.SourceColoredPicardRealRecurrence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Nonempty X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (sdata : SourceHeatKernelProperties.SemigroupData μ p)
  (dh dw q c C : ℝ) (hdh : 0 < dh) (hdw : 0 < dw) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y, c*t^(-(dh/dw))*Real.exp (-(C*(dist x y^dw/t)^q)) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-(dh/dw))*Real.exp (-(c*(dist x y^dw/t)^q)))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < dh/dw) (hD : 0 < 1+2*γ-dh/dw)
  (κ W : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "r" => dh/dw
local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper p r dw q c C hc hC hupper
local notation "M" => ColoredPicardRealRecurrence.momentAt μ p heat r C ub γ hγ hγr
  (le_of_lt hC) hD u₀ h₀ hb β D basis

include sdata hdh hdw hq hlower hκ hW hw in
/-- P084-03 for the actual original positive-color Picard moments and ordinary time integral. -/
theorem moment_succ_le (n : ℕ) (T : ℝ) (hT : 0 < T) :
    M (n+1) T ≤ HeatExponentialEnergy.coefficient γ r C * β^2 *
      ∫ s in Ioo (0:ℝ) T, (T-s)^(2*γ-r) * M n s := by
  have hm := SourceColoredPicardMeasurability.measurable_moment μ p heat sdata dh dw q c C
    hdh hdw hq hc hC hlower hupper γ hγ hγr hD κ W hκ hW hw u₀ h₀ hb β D basis n
  exact ColoredPicardRealRecurrence.moment_succ_le μ p heat r C ub γ hγ hγr (le_of_lt hC) hD
    u₀ h₀ hb β D basis n ⟨T,hT.le⟩ hT hm

end BCCK.SourceColoredPicardRealRecurrence
