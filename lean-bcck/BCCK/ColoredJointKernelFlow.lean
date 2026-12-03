module
public import BCCK.KernelFlowVersion
public import BCCK.ColoredExtendedIntervalKernel

/-! # Original jointly interval-measurable colored flow -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredJointKernelFlow
open FundamentalWhiteJoint

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
local notation "G" => ColoredExtendedIntervalKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "hmG" => ColoredExtendedIntervalKernel.measurable_kernel_ambient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "hmK" => ColoredNonnegativeKernel.measurable_kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
local notation "heG" => ColoredExtendedIntervalKernel.kernel_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The jointly interval-measurable source kernel satisfies fixed-pair, row and operator composition. -/
theorem composition (a b t : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbt : b < t) :
    (∀ x y, (fun ω ↦ G a t ha (hab.trans hbt) ((x,y),ω)) =ᵐ[P]
      fun ω ↦ ∫⁻ z, G b t (ha.trans hab.le) hbt ((x,z),ω)*G a b ha hab ((z,y),ω) ∂μ) ∧
    (∀ x, ∀ᵐ ω ∂P, ∀ᵐ y ∂μ, G a t ha (hab.trans hbt) ((x,y),ω) =
      ∫⁻ z, G b t (ha.trans hab.le) hbt ((x,z),ω)*G a b ha hab ((z,y),ω) ∂μ) ∧
    (∀ (f : X → ℝ≥0∞), Measurable f → ∀ x,
      (fun ω ↦ NonnegativeKernelOperator.apply μ (G a t ha (hab.trans hbt)) f (x,ω)) =ᵐ[P]
        fun ω ↦ ∫⁻ z, G b t (ha.trans hab.le) hbt ((x,z),ω) *
          NonnegativeKernelOperator.apply μ (G a b ha hab) f (z,ω) ∂μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let hb := ha.trans hab.le
  let hat := hab.trans hbt
  let K₀ := K a t ha hat
  let K₁ := K b t hb hbt
  let K₂ := K a b ha hab
  let Z₀ := G a t ha hat
  let Z₁ := G b t hb hbt
  let Z₂ := G a b ha hab
  have h₀ := heG a t ha hat
  have h₁ := heG b t hb hbt
  have h₂ := heG a b ha hab
  have hF := ColoredNonnegativeKernel.compose_kernel μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a b t ha hab hbt
  exact ⟨KernelFlowVersion.fixed_pair μ P K₀ K₁ K₂ Z₀ Z₁ Z₂
    (hmK b t hb hbt) (hmK a b ha hab) (hmG b t hb hbt) (hmG a b ha hab) h₀ h₁ h₂ hF,
    KernelFlowVersion.row μ P K₀ K₁ K₂ Z₀ Z₁ Z₂
      (hmK b t hb hbt) (hmK a b ha hab) (hmG a t ha hat) (hmG b t hb hbt) (hmG a b ha hab)
      h₀ h₁ h₂ hF,
    KernelFlowVersion.profile μ P K₀ K₁ K₂ Z₀ Z₁ Z₂
      (hmK b t hb hbt) (hmK a b ha hab) (hmG a t ha hat) (hmG b t hb hbt) (hmG a b ha hab)
      h₀ h₁ h₂ hF⟩

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The jointly interval-measurable kernel has the genuine heat mean on all nonnegative profiles. -/
theorem mean_profile (a t : ℝ) (ha : 0 ≤ a) (hat : a < t)
    (f : X → ℝ≥0∞) (hf : Measurable f) (x : X) :
    (∫⁻ ω, NonnegativeKernelOperator.apply μ (G a t ha hat) f (x,ω) ∂P) =
      ∫⁻ y, ENNReal.ofReal (p (t-a) x y)*f y ∂μ := by
  have he := ColoredExtendedIntervalKernel.profile_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a t ha hat f x
  exact (lintegral_congr_ae he).trans
    (ColoredNonnegativeKernel.mean_profile μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a t ha hat f hf x)

end BCCK.ColoredJointKernelFlow
