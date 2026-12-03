module
public import BCCK.ColoredOrderedNorm
public import BCCK.FundamentalColoredJoint
public import BCCK.CompletedTensorAppend
public import BCCK.TemporalExtension
/-! # Integrability of original colored ordered tensor blocks

For fixed positive early and late durations and fixed degrees, the literal
shared-point block is a Bochner-integrable curve in the original completed
covariance tensor space. Joint strong measurability comes from the actual
ordered-test construction. The original sub-Gaussian bounds dominate its norm
by two genuine heat rows, whose product is integrable by Chapman--Kolmogorov.

This finite-degree statement does not identify its integral with the cut
coefficient or assert an all-degree colored flow identity.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
namespace BCCK.ColoredBlockIntegrability
open PAM.OrderedWienerTensor
open FundamentalWhiteJoint
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
local notation "Base" => SobolevCompletion.Hilbert
  (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable))
local notation "TN" => TemporalNoise.Space Base
local notation "O" => ColoredOrderedNorm.ordered μ p heat β r dw c C hc hC γ hγ h2γr hD hu
local notation "J" => TemporalExtension.shift (H := Base)
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

set_option maxHeartbeats 1200000 in
/-- The actual original ordered tensor is strongly measurable in its first endpoint. -/
theorem stronglyMeasurable_left (n : ℕ) (T : ℝ) (hT : 0 < T) (y : X) :
    StronglyMeasurable (fun z ↦ O n T hT z y) := by
  have hm : Measurable (fun z : X ↦ (⟨(T,(z,y)),hT⟩ : Parameter X)) := by fun_prop
  simpa only [ColoredOrderedNorm.ordered, RieszSobolev.Sobolev,
    RieszSobolev.transform, Function.comp_def] using
    (FundamentalColoredJoint.stronglyMeasurable_ordered μ p heat β r dw c C hc hC
      γ hγ h2γr hD hu n).comp_measurable hm

set_option maxHeartbeats 1200000 in
/-- The actual original ordered tensor is strongly measurable in its second endpoint. -/
theorem stronglyMeasurable_right (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    StronglyMeasurable (fun z ↦ O n T hT x z) := by
  have hm : Measurable (fun z : X ↦ (⟨(T,(x,z)),hT⟩ : Parameter X)) := by fun_prop
  simpa only [ColoredOrderedNorm.ordered, RieszSobolev.Sobolev,
    RieszSobolev.transform, Function.comp_def] using
    (FundamentalColoredJoint.stronglyMeasurable_ordered μ p heat β r dw c C hc hC
      γ hγ h2γr hD hu n).comp_measurable hm

/-- Append the early ordered tensor to the genuinely shifted late ordered tensor. -/
def block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    HilbertPower TN (n+m) :=
  CompletedTensorAppend.append TN n m (O n a ha z y)
    (HilbertTensorTransport.completedMap (J a ha.le) m
      (O m (T-a) (sub_pos.mpr haT) x z))
local notation "B" => block μ p heat β r dw c C hc hC γ hγ h2γr hD hu

set_option maxHeartbeats 1200000 in
/-- The literal shared-point tensor block is strongly measurable. -/
theorem stronglyMeasurable_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    StronglyMeasurable (fun z ↦ B n m a T ha haT x y z) := by
  have he := stronglyMeasurable_left μ p heat β r dw c C hc hC γ hγ h2γr hD hu n a ha y
  have hl := stronglyMeasurable_right μ p heat β r dw c C hc hC γ hγ h2γr hD hu
    m (T-a) (sub_pos.mpr haT) x
  have hls := Continuous.comp_stronglyMeasurable
    (HilbertTensorTransport.completedMap (J a ha.le) m).continuous hl
  simpa only [block,Function.comp_def] using
    (CompletedTensorAppend.continuous_append TN n m).comp_stronglyMeasurable (he.prodMk hls)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Completed append and the actual temporal shift preserve the exact product norm. -/
theorem norm_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    ‖B n m a T ha haT x y z‖ = ‖O n a ha z y‖ * ‖O m (T-a) (sub_pos.mpr haT) x z‖ := by
  unfold block
  rw [CompletedTensorAppend.norm_append,LinearIsometry.norm_map]

include μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu in
/-- Original heat domination and Chapman--Kolmogorov give genuine Bochner integrability. -/
theorem integrable_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    Integrable (fun z ↦ B n m a T ha haT x y z) μ := by
  obtain ⟨A,hA,hEarly⟩ := ColoredOrderedNorm.norm_profile μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu n a ha
  obtain ⟨D,hD0,hLate⟩ := ColoredOrderedNorm.norm_profile μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu m (T-a) (sub_pos.mpr haT)
  have hσ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hI := (heat.chapman (σ*(T-a)) (mul_pos hσ (sub_pos.mpr haT))
    (σ*a) (mul_pos hσ ha) x y).1
  apply (hI.const_mul (A*D)).mono'
    (stronglyMeasurable_block μ p heat β r dw c C hc hC γ hγ h2γr hD hu
      n m a T ha haT x y).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [norm_block]
  calc
    _ ≤ (A*p (σ*a) z y)*(D*p (σ*(T-a)) x z) :=
      mul_le_mul (hEarly z y) (hLate x z) (norm_nonneg _)
        (mul_nonneg hA (heat.nonneg (σ*a) (mul_pos hσ ha) z y))
    _ = _ := by ring
end BCCK.ColoredBlockIntegrability
