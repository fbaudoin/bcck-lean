module
public import BCCK.ColoredIntervalJointVersion
public import BCCK.ColoredNonnegativeKernel
public import BCCK.KernelAverageCongruence

/-! # Extended nonnegative representative of the original colored interval kernel -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredExtendedIntervalKernel
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "Aug" => fun a b ↦ PAM.IndependenceCompletion.augment (D.supportedSigma (Ioo a b)) P


local notation "Z" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

local notation "EChoice" => ColoredIntervalJointVersion.exists_kernel μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu D basis

/-- The selected original interval kernel, regarded as an extended nonnegative density. -/
def kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (q : (X × X) × Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((EChoice a t ha hat).choose q)

local notation "K" => kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

/-- Joint measurability keeps the original completed interval information. -/
theorem measurable_kernel (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    @Measurable _ _ ((inferInstance : MeasurableSpace (X × X)).prod (Aug a t)) _ (K a t ha hat) :=
  (EChoice a t ha hat).choose_spec.1.ennreal_ofReal

/-- The selected field has the same ambient measurable representative. -/
theorem measurable_kernel_ambient (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) :
    Measurable (K a t ha hat) :=
  (measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat).mono
    (MeasurableSpace.prod_mono le_rfl (@PAM.IndependenceCompletion.augment_le Ω mΩ P _
      (D.supportedSigma (Ioo a t)) (D.supportedSigma_le (Ioo a t)))) le_rfl

/-- The extended kernel has the literal original field image at each fixed endpoint. -/
theorem raw_ae (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x y : X) :
    (fun ω ↦ K a t ha hat ((x,y),ω)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (Z a ha (⟨(t-a,(x,y)),sub_pos.mpr hat⟩,ω)) :=
  ((EChoice a t ha hat).choose_spec.2 x y).mono
    (fun _ h ↦ congrArg ENNReal.ofReal h)
local notation "G" => K
local notation "Clip" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC
  γ hγ h2γr hD hl hu D basis

/-- The interval-measurable version agrees with the clipped source kernel at each fixed pair. -/
theorem kernel_ae (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x y : X) :
    (fun ω ↦ G a t ha hat ((x,y),ω)) =ᵐ[P] fun ω ↦ Clip a t ha hat ((x,y),ω) := by
  apply (raw_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat x y).trans
  apply ae_of_all
  intro ω
  unfold ColoredNonnegativeKernel.kernel ColoredEndpointPositivity.nonnegative
  simp

/-- Every literal joint colored average preserves the original clipped-kernel operator. -/
theorem profile_ae (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (f : X → ℝ≥0∞) (x : X) :
    (fun ω ↦ NonnegativeKernelOperator.apply μ (G a t ha hat) f (x,ω)) =ᵐ[P]
      (fun ω ↦ NonnegativeKernelOperator.apply μ (Clip a t ha hat) f (x,ω)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact KernelAverageCongruence.average_ae μ P (G a t ha hat) (Clip a t ha hat)
    (measurable_kernel_ambient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat)
    (ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis a t ha hat) x
    (kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat x)
    (fun q ↦ f q.1)

end BCCK.ColoredExtendedIntervalKernel
