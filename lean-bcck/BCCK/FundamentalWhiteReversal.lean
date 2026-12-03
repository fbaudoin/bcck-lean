module
public import BCCK.FundamentalWhiteReverseKernel
public import BCCK.FundamentalWhiteInterval

/-! # Reversal of the original white endpoint field and its coordinate laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FundamentalWhiteReversal
open FundamentalWhiteJoint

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



local notation "E" => fun T ↦ TemporalReflection.isometry (H := Lp ℝ 2 μ) 0 T le_rfl
local notation "Ref" => fun T ↦ IsonormalTimeTransport.data D (E T)
local notation "UB" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "V" => fun d ↦ FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu d basis
local notation "F" => fun d ↦ FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu d basis

omit [BorelSpace X] [SecondCountableTopology X] in
theorem value_eq (T : ℝ) (hT : 0 < T) (x y : X) :
    V (Ref T) T hT x y = V D T hT y x := by
  unfold FundamentalWhiteSum.value
  apply tsum_congr
  intro n
  simp only [FundamentalWhiteNorm.term]
  rw [WienerIsometryTransport.integral D basis (E T) n,
    FundamentalWhiteReverseKernel.reflect_kernel p β T μ heat r C hr hr1 hC.le UB n hT x y]

include hdw hl in
theorem field_ae (T : ℝ) (hT : 0 < T) (x y : X) :
    (fun ω ↦ F (Ref T) (⟨(T,(x,y)),hT⟩,ω)) =ᵐ[P] fun ω ↦ F D (⟨(T,(y,x)),hT⟩,ω) := by
  have h₁ := FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu
    (Ref T) basis ⟨(T,(x,y)),hT⟩
  have h₂ := FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu
    D basis ⟨(T,(y,x)),hT⟩
  have he := value_eq μ p heat β r dw c C hc hC hr hr1 hu D basis T hT x y
  filter_upwards [h₁,h₂] with ω h₁ h₂
  exact h₁.trans ((congrArg (fun f : Lp ℝ 2 P ↦ f ω) he).trans h₂.symm)

include hdw hl in
/-- The white initial kernel and its actual transpose have identical product-coordinate laws. -/
theorem joint_law (T : ℝ) (hT : 0 < T) :
    IdentDistrib (fun ω (b : X × X) ↦ F D (⟨(T,b),hT⟩,ω))
      (fun ω (b : X × X) ↦ F D (⟨(T,b.swap),hT⟩,ω)) P P := by
  let e := (E T)
  let VE := fun (d : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (b : X × X) ↦ V d T hT b.1 b.2
  have h (b : X × X) : (VE D b,VE (Ref T) b) ∈ IsonormalCommonLaw.space D e := by
    let K := fun n ↦ FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le UB n T hT b.1 b.2
    exact IsonormalCommonLaw.series_pair_mem D e basis K _ _
      (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu
        D basis T hT b.1 b.2)
      (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu
        (Ref T) basis T hT b.1 b.2)
  have hm := FundamentalWhiteJoint.measurable_field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis
  refine IsonormalCommonLaw.joint_law_versions D e (VE D) (VE (Ref T)) h _ _ ?_ ?_ ?_ ?_
  · intro b
    exact hm.comp (measurable_const.prodMk measurable_id)
  · intro b
    exact hm.comp (measurable_const.prodMk measurable_id)
  · intro b
    exact FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu
      D basis ⟨(T,b),hT⟩
  · intro b
    exact (field_ae μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis T hT b.1 b.2).symm.trans
      (FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu
        (Ref T) basis ⟨(T,b),hT⟩)

end BCCK.FundamentalWhiteReversal
