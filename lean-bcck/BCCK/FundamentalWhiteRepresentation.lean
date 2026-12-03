module
public import BCCK.FundamentalSpatialIntegral
public import BCCK.FundamentalSpatialSeries
/-! # Original white initial-data chaos sums as endpoint Bochner averages

Every original coefficient is spatially reconstructed, and the proved entire
series interchange identifies the same source L² random variable. Scalar
joint-representative recovery and stochastic flow laws remain separate.
-/
@[expose] public section
open MeasureTheory Set UniformSpace Filter
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalWhiteRepresentation
open FundamentalSpatialTensor
open PAM.OrderedWienerTensor
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "H" => WhiteNoiseSpace.Space μ
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C


local notation "V" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis
variable (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)


local notation "U" => WhiteSourceChaosSum.value μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb D basis

include hdw hl in
/-- The original source chaos sum is the genuine spatial Bochner integral of its endpoint sum. -/
theorem value_eq_integral (T : ℝ) (hT : 0 < T) (x : X) :
    U T hT x = ∫ y, f y • V T hT x y ∂μ := by
  have hSource := WhiteSourceChaosSum.hasSum_value μ p heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb D basis T hT x
  have hEndpoint := FundamentalSpatialSeries.hasSum_integral μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis f hf hb T hT x
  have hBare := FundamentalSpatialIntegral.integral_term_family μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis f hf hb T hT x
  have hAlias : (fun n ↦ ∫ y, f y • I n T hT x y ∂μ) =
      (fun n ↦ ∫ y, f y • HilbertWienerTransport.integral D basis n (K n T hT x y) ∂μ) := by
    funext n
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y ↦ congrArg (fun z ↦ f y • z)
      (FundamentalSpatialIntegral.term_eq_integral μ p heat β r dw c C hc hC hr hr1 hu D basis
        n T hT x y))
  have hCoefficients := hAlias.trans hBare
  have hEndpoint' := hCoefficients ▸ hEndpoint
  exact hSource.unique hEndpoint'
end BCCK.FundamentalWhiteRepresentation
