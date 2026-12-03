module
public import BCCK.GivenGaussianPositivity
public import BCCK.AhlforsSeparability
/-! # Source white geometry discharges original Gaussian positivity separability

The literal original Ahlfors/Borel bounds derive sigma-finiteness and second
countability, then actual spatial L² separability. Thus same-D white Gaussian
damping positivity has no extra source separability assumption. This is the
Gaussian-calculus bridge, not a solution/Feynman–Kac positivity assertion.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.WhiteGaussianPositivity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (dh c C : ℝ) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
    ENNReal.ofReal (c * r ^ dh) ≤ μ (Metric.ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ dh))

include o dh c C hc hlower hupper in
/-- Actual source bounds derive original spatial white L² separability. -/
theorem spatial_separable : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh C hupper
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlower hupper
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  infer_instance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

include o dh c C hc hlower hupper basis in
/-- Strict original white-noise damping positivity under the actual source measure geometry. -/
theorem damping_pos (s : ℝ≥0) (hs : 0 < s)
    (F : FiniteWienerPolynomials.NoiseL2 D) (hn : 0 ≤ᵐ[P] (F.val : Ω → ℝ)) (hz : F ≠ 0) :
    ∀ᵐ ω ∂P, 0 < PAM.WienerDamping.damping
      (HilbertNoisePresentation.unitMass (H := Lp ℝ 2 μ)) D.indexedNoise s F.val ω := by
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) :=
    spatial_separable μ o dh c C hc hlower hupper
  exact GivenGaussianPositivity.damping_pos D basis s hs F hn hz
end BCCK.WhiteGaussianPositivity
