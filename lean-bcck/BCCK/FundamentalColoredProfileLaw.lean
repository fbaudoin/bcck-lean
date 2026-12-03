module
public import BCCK.FundamentalColoredInterval
public import BCCK.FundamentalColoredFieldReversal
public import BCCK.IsonormalProfileLaw

/-! # Original colored endpoint fields as random spatial classes -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FundamentalColoredProfileLaw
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



variable {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
  (ν : Measure A) [SFinite ν] (b : A → X × X) (hb : Measurable b)

local notation "D'" => IsonormalTimeTransport.data D
local notation "J" => fun d ↦ FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis
local notation "V" => fun d ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis

/-- The actual joint original field restricted along a measurable endpoint selection. -/
def endpoint (T : ℝ) (hT : 0 < T) (q : A × Ω) : ℝ := J D (⟨(T,b q.1),hT⟩,q.2)

omit [MeasurableSpace.CountablyGenerated A] in
include hb in
theorem measurable_endpoint (T : ℝ) (hT : 0 < T) :
    Measurable (endpoint μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b T hT) :=
  (FundamentalColoredJoint.measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis).comp
    (((measurable_const.prodMk (hb.comp measurable_fst)).subtype_mk).prodMk measurable_snd)

local notation "F" => fun d b T hT ↦ endpoint μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis b T hT
local notation "MF" => fun d b hb T hT ↦ measurable_endpoint μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis b hb T hT

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
include hb in
/-- Transport of the original chaos controls the law of any measurable profile selection. -/
theorem transport (e : TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable) →ₗᵢ[ℝ] TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable))
    (T : ℝ) (hT : 0 < T) (d : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
    (b' : A → X × X) (hb' : Measurable b')
    (hcV : ∀ a, V (D' e) T hT (b a).1 (b a).2 = V d T hT (b' a).1 (b' a).2) :
    @IdentDistrib Ω Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (KernelProfileLaw.profile ν (F D b T hT) (MF D b hb T hT))
      (KernelProfileLaw.profile ν (F d b' T hT) (MF d b' hb' T hT)) P P := by
  let q : A → Parameter X := fun a ↦ ⟨(T,b a),hT⟩
  have hq : Measurable q := (measurable_const.prodMk hb).subtype_mk
  let vals := fun (d : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P) ↦
    (fun a : Parameter X ↦ V d a.val.1 a.property a.val.2.1 a.val.2.2) ∘ q
  have hsm (d : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P) : StronglyMeasurable (vals d) := by
    have h := FundamentalColoredJoint.stronglyMeasurable_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis
    have hcom := h.comp_measurable hq
    exact hcom
  have hs (a : A) : (vals D a,vals (D' e) a) ∈ IsonormalCommonLaw.space D e := by
    let K := fun n ↦ FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
      heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD
      (FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu) n T hT (b a).1 (b a).2
    exact IsonormalCommonLaw.series_pair_mem D e basis K _ _
      (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis T hT (b a).1 (b a).2)
      (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu (D' e) basis T hT (b a).1 (b a).2)
  exact IsonormalProfileLaw.identDistrib D e ν (vals D) (vals (D' e)) (hsm D) (hsm (D' e))
    hs _ _ (MF D b hb T hT) (MF d b' hb' T hT)
    (fun a ↦ FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ⟨(T,b a),hT⟩)
    (fun a ↦ by
      have h := FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis ⟨(T,b' a),hT⟩
      filter_upwards [h] with ω hw
      exact hw.trans (congrArg (fun v : Lp ℝ 2 P ↦ v ω) (hcV a).symm))


include hb in
/-- The law of the actual spatial profile is stationary in the deterministic interval start. -/
theorem stationary (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    @IdentDistrib Ω Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (KernelProfileLaw.profile ν (F D b T hT) (MF D b hb T hT))
      (KernelProfileLaw.profile ν (F (D' (TemporalExtension.shift a ha)) b T hT)
        (MF (D' (TemporalExtension.shift a ha)) b hb T hT)) P P :=
  transport μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν b hb
    (TemporalExtension.shift (H := (RieszSobolev.Sobolev μ γ p heat.measurable)) a ha) T hT
    (D' (TemporalExtension.shift a ha)) b hb (fun _ ↦ rfl)

include hb in
/-- Colored transposition preserves the law of each actual spatial endpoint selection. -/
theorem reversal (T : ℝ) (hT : 0 < T) :
    @IdentDistrib Ω Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (KernelProfileLaw.profile ν (F D b T hT) (MF D b hb T hT))
      (KernelProfileLaw.profile ν (F D (Prod.swap ∘ b) T hT)
        (MF D (Prod.swap ∘ b) (measurable_swap.comp hb) T hT)) P P :=
  transport μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis ν b hb
    (TemporalReflection.isometry (H := RieszSobolev.Sobolev μ γ p heat.measurable) 0 T le_rfl)
    T hT D (Prod.swap ∘ b) (measurable_swap.comp hb) (fun a ↦
      FundamentalColoredFieldReversal.value_eq μ p heat β r dw c C hc hC γ hγ h2γr hD hu
        D basis T hT (b a).1 (b a).2)

end BCCK.FundamentalColoredProfileLaw
