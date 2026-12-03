module
public import BCCK.FundamentalWhiteRepresentation
public import BCCK.ProbabilityL2BochnerSections
public import BCCK.WhiteChaosConvolution
/-! # The actual same-sample white solution has the original endpoint-field representation

At each positive deterministic time and observation point, the literal scalar
spatial integral is genuinely integrable on almost every original sample and
agrees almost surely with the already chosen original white solution field.
No replacement probability model or supplied scalar integral identity is used.
-/
@[expose] public section
open MeasureTheory Set UniformSpace Filter
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalWhiteFieldRepresentation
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


local notation "Z" => FundamentalWhiteJoint.field p β μ heat r dw c C
  hdw hc hC hr hr1 hl hu D basis
local notation "u" => WhiteChaosConvolution.coefficient μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb D basis

/-- The actual original endpoint field weighted by the original initial representative. -/
def weighted (T : ℝ) (hT : 0 < T) (x : X) (q : X × Ω) : ℝ :=
  f q.1 * Z (⟨(T,(x,q.1)),hT⟩,q.2)

include hf in
/-- This original scalar field is genuinely jointly measurable. -/
theorem measurable_weighted (T : ℝ) (hT : 0 < T) (x : X) :
    Measurable (weighted μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f T hT x) := by
  unfold weighted
  apply (hf.comp measurable_fst).mul
  exact (FundamentalWhiteJoint.measurable_field p β μ heat r dw c C
    hdw hc hC hr hr1 hl hu D basis).comp (by fun_prop)

/-- The same chosen original white solution is the literal scalar endpoint-field average.
Section integrability is proved on original Ω/P; no target field identity is assumed. -/
theorem field_representation (T : ℝ) (hT : 0 < T) (x : X) :
    (∀ᵐ ω ∂P, Integrable (fun y ↦ f y * Z (⟨(T,(x,y)),hT⟩,ω)) μ) ∧
      (fun ω ↦ u ((T,ω),x)) =ᵐ[P]
        (fun ω ↦ ∫ y, f y * Z (⟨(T,(x,y)),hT⟩,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F : X → Lp ℝ 2 P := fun y ↦ f y • V T hT x y
  let g : X × Ω → ℝ := weighted μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f T hT x
  have hF : Integrable F μ := FundamentalSpatialSeries.integrable_value μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis f hf hb T hT x
  have hg : Measurable g := measurable_weighted μ p heat β r dw c C hdw hc hC hr hr1 hl hu
    D basis f hf T hT x
  have hrep : ∀ᵐ y ∂μ, (F y : Ω → ℝ) =ᵐ[P] (fun ω ↦ g (y,ω)) := by
    apply Filter.Eventually.of_forall
    intro y
    have hz := FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu
      D basis (⟨(T,(x,y)),hT⟩ : FundamentalWhiteJoint.Parameter X)
    filter_upwards [Lp.coeFn_smul (f y) (V T hT x y),hz] with ω hω hzω
    change (f y • V T hT x y) ω = f y * Z (⟨(T,(x,y)),hT⟩,ω)
    rw [hω]
    change f y * V T hT x y ω = f y * Z (⟨(T,(x,y)),hT⟩,ω)
    rw [hzω]
  have hSec := ProbabilityL2BochnerSections.sections_integrable μ P F g hF hg hrep
  have hScalar := ProbabilityL2BochnerSections.integral_ae μ P F g hF hg hrep
  have hClass := FundamentalWhiteRepresentation.value_eq_integral μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis f hf hb T hT x
  have hClassAE : (U T hT x : Ω → ℝ) =ᵐ[P] (∫ y, F y ∂μ : Lp ℝ 2 P) :=
    Filter.Eventually.of_forall (fun ω ↦ congrArg (fun v : Lp ℝ 2 P ↦ v ω) hClass)
  have hU := WhiteChaosJointField.field_ae μ p heat.measurable heat.nonneg heat.mass heat.symmetric
    heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb D basis T hT x
  exact ⟨hSec,hU.trans (hClassAE.trans hScalar)⟩
end BCCK.FundamentalWhiteFieldRepresentation
