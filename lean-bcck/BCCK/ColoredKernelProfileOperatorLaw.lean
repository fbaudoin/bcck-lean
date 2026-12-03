module
public import BCCK.KernelProfileDecoder
public import BCCK.ColoredPositiveKernelLaws
public import BCCK.ColoredNonnegativeKernel

/-! # Stationarity and reversal of literal positive colored spatial averages -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredKernelProfileOperatorLaw
open FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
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

local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "D'" => IsonormalTimeTransport.data D
local notation "K" => ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis


local notation "F" => fun d b T hT ↦ FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b T hT
local notation "MF" => fun d b hb T hT ↦ FundamentalColoredProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b hb T hT

/-- The law of each original colored averaging operator on a fixed measurable profile
depends only on the actual elapsed time. -/
theorem stationary (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x : X)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    IdentDistrib
      (fun ω ↦ NonnegativeKernelOperator.apply μ (K 0 (t-a) le_rfl (sub_pos.mpr hat)) f (x,ω))
      (fun ω ↦ NonnegativeKernelOperator.apply μ (K a t ha hat) f (x,ω)) P P := by
  let T := t-a
  have hT : 0 < T := sub_pos.mpr hat
  let b : X → X × X := fun y ↦ (x,y)
  have hb : Measurable b := measurable_const.prodMk measurable_id
  let f₀ : X × Ω → ℝ := fun q ↦ max 0 (F (D' (J 0 le_rfl)) b T hT q)
  let f₁ : X × Ω → ℝ := fun q ↦ max 0 (F (D' (J a ha)) b T hT q)
  have h₀ : Measurable f₀ := measurable_const.max (MF (D' (J 0 le_rfl)) b hb T hT)
  have h₁ : Measurable f₁ := measurable_const.max (MF (D' (J a ha)) b hb T hT)
  have h := ColoredPositiveKernelLaws.stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis μ b hb a T ha hT
  have hL := KernelProfileDecoder.identDistrib_average μ f hf f₀ h₀ f₁ h₁ P P h
  have e₀ (ω : Ω) : (∫⁻ y, ENNReal.ofReal (f₀ (y,ω)) * f y ∂μ) =
      NonnegativeKernelOperator.apply μ (K 0 (t-a) le_rfl (sub_pos.mpr hat)) f (x,ω) := by
    apply lintegral_congr
    intro y
    unfold f₀ ColoredNonnegativeKernel.kernel ColoredEndpointPositivity.nonnegative
      FundamentalColoredInterval.field FundamentalColoredProfileLaw.endpoint
    simp only [sub_zero,T,b]
  rw [← funext e₀]
  exact hL

/-- Whole-row reversal also preserves any literal nonnegative weighted spatial average. -/
theorem reverse_averages (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x : X)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    IdentDistrib
      (fun ω ↦ NonnegativeKernelOperator.apply μ (K a t ha hat) f (x,ω))
      (fun ω ↦ ∫⁻ y, K a t ha hat ((y,x),ω) * f y ∂μ) P P := by
  let T := t-a
  have hT : 0 < T := sub_pos.mpr hat
  let b : X → X × X := fun y ↦ (x,y)
  have hb : Measurable b := measurable_const.prodMk measurable_id
  let d := D' (J a ha)
  let f₀ : X × Ω → ℝ := fun q ↦ max 0 (F d b T hT q)
  let f₁ : X × Ω → ℝ := fun q ↦ max 0 (F d (Prod.swap ∘ b) T hT q)
  have h₀ : Measurable f₀ := measurable_const.max (MF d b hb T hT)
  have h₁ : Measurable f₁ := measurable_const.max (MF d (Prod.swap ∘ b)
    (measurable_swap.comp hb) T hT)
  exact KernelProfileDecoder.identDistrib_average μ f hf f₀ h₀ f₁ h₁ P P
    (ColoredPositiveKernelLaws.reversal μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis μ b hb a T ha hT)

end BCCK.ColoredKernelProfileOperatorLaw
