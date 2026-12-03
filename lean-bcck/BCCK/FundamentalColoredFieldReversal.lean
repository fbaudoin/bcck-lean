module
public import BCCK.FundamentalColoredReverseKernel
public import BCCK.FundamentalColoredInterval

/-! # Reversal of the original colored endpoint field and its coordinate laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalColoredFieldReversal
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


local notation "E" => fun T ↦ TemporalReflection.isometry (H := RieszSobolev.Sobolev μ γ p heat.measurable) 0 T le_rfl
local notation "Ref" => fun T ↦ IsonormalTimeTransport.data D (E T)
local notation "UB" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "V" => fun d ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis
local notation "F" => fun d ↦ FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis

omit [BorelSpace X] [SecondCountableTopology X] in
theorem value_eq (T : ℝ) (hT : 0 < T) (x y : X) :
    V (Ref T) T hT x y = V D T hT y x := by
  unfold FundamentalColoredSum.value
  apply tsum_congr
  intro n
  simp only [FundamentalColoredWiener.term]
  rw [WienerIsometryTransport.integral D basis (E T) n,
    FundamentalColoredReverseKernel.reflect_kernel p β T μ heat γ r C hγ h2γr hC.le hD UB n hT x y]

include hdw hl in
theorem field_ae (T : ℝ) (hT : 0 < T) (x y : X) :
    (fun ω ↦ F (Ref T) (⟨(T,(x,y)),hT⟩,ω)) =ᵐ[P] fun ω ↦ F D (⟨(T,(y,x)),hT⟩,ω) := by
  have h₁ := FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    (Ref T) basis ⟨(T,(x,y)),hT⟩
  have h₂ := FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    D basis ⟨(T,(y,x)),hT⟩
  have he := value_eq μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis T hT x y
  filter_upwards [h₁,h₂] with ω h₁ h₂
  exact h₁.trans ((congrArg (fun f : Lp ℝ 2 P ↦ f ω) he).trans h₂.symm)

include hdw hl in
/-- The colored initial kernel and its actual transpose have identical product-coordinate laws. -/
theorem joint_law (T : ℝ) (hT : 0 < T) :
    IdentDistrib (fun ω (b : X × X) ↦ F D (⟨(T,b),hT⟩,ω))
      (fun ω (b : X × X) ↦ F D (⟨(T,b.swap),hT⟩,ω)) P P := by
  let e := (E T)
  let VE := fun (d : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P) (b : X × X) ↦ V d T hT b.1 b.2
  have h (b : X × X) : (VE D b,VE (Ref T) b) ∈ IsonormalCommonLaw.space D e := by
    let K := fun n ↦ FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
      heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD UB n T hT b.1 b.2
    exact IsonormalCommonLaw.series_pair_mem D e basis K _ _
      (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis T hT b.1 b.2)
      (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        (Ref T) basis T hT b.1 b.2)
  have hm := FundamentalColoredJoint.measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
  refine IsonormalCommonLaw.joint_law_versions D e (VE D) (VE (Ref T)) h _ _ ?_ ?_ ?_ ?_
  · intro b
    exact hm.comp (measurable_const.prodMk measurable_id)
  · intro b
    exact hm.comp (measurable_const.prodMk measurable_id)
  · intro b
    exact FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis ⟨(T,b),hT⟩
  · intro b
    exact (field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis T hT b.1 b.2).symm.trans
      (FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        (Ref T) basis ⟨(T,b),hT⟩)

end BCCK.FundamentalColoredFieldReversal
