module
public import BCCK.FundamentalWhiteInterval
public import BCCK.FundamentalColoredInterval

/-! # Exact original endpoint kernel mean for both admissible noise branches -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalIntervalMean
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete]

include hdw hl in
/-- The original unmodified endpoint field has the exact heat mean in each noise branch. -/
theorem mean :
    (∀ (hr : 0 ≤ r) (hr1 : r < 1) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
      {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
      (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (x y : X),
      (∫ ω, FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu
        D basis s hs (⟨(t-s,(x,y)),sub_pos.mpr hst⟩,ω) ∂P) = p (t-s) x y) ∧
    (∀ (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
      (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
      {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
      (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) (x y : X),
      (∫ ω, FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ hγr hD hl hu
        D basis s hs (⟨(t-s,(x,y)),sub_pos.mpr hst⟩,ω) ∂P) = p (t-s) x y) := by
  constructor
  · intro hr hr1 D ι basis s t hs hst x y
    exact FundamentalWhiteInterval.mean μ p heat β r dw c C hdw hc hC hr hr1 hl hu
      D basis s hs ⟨(t-s,(x,y)),sub_pos.mpr hst⟩
  · intro γ hγ hγr hD D ι basis s t hs hst x y
    exact FundamentalColoredInterval.mean μ p heat β r dw c C hdw hc hC γ hγ hγr hD hl hu
      D basis s hs ⟨(t-s,(x,y)),sub_pos.mpr hst⟩
end BCCK.FundamentalIntervalMean
