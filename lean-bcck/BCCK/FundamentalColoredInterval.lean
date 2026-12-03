module
public import BCCK.FundamentalColoredJoint
public import BCCK.FundamentalColoredMean
public import BCCK.ShiftedIntervalSigma
public import BCCK.IsonormalCommonLaw

/-! # The original jointly measurable colored endpoint sum on a deterministic interval -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set UniformSpace
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FundamentalColoredInterval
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


local notation "Shift" => fun a ha ↦ IsonormalTimeTransport.data D (TemporalExtension.shift a ha)
local notation "Aug" => fun A ↦ PAM.IndependenceCompletion.augment (D.supportedSigma A) P

/-- The actual original colored field with observation start a and positive duration. -/
def field (a : ℝ) (ha : 0 ≤ a) : Parameter X × Ω → ℝ :=
  FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu (Shift a ha) basis

local notation "Z" => field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

theorem measurable_field (a : ℝ) (ha : 0 ≤ a) : Measurable (Z a ha) :=
  FundamentalColoredJoint.measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu (Shift a ha) basis

/-- Stationarity holds for the full product-coordinate law of the actual colored endpoint field. -/
theorem stationary (a : ℝ) (ha : 0 ≤ a) (T : ℝ) (hT : 0 < T) :
    IdentDistrib
      (fun ω (b : X × X) ↦ FundamentalColoredJoint.field μ p heat β r dw c C
        hdw hc hC γ hγ h2γr hD hl hu D basis (⟨(T,b),hT⟩,ω))
      (fun ω (b : X × X) ↦ Z a ha (⟨(T,b),hT⟩,ω)) P P := by
  let e := TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable) a ha
  let D' := Shift a ha
  let V := fun (d : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P) (b : X × X) ↦
    FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu d basis T hT b.1 b.2
  have hs (b : X × X) : (V D b,V D' b) ∈ IsonormalCommonLaw.space D e := by
    let K := fun n ↦ FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
      heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD
      (FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu) n T hT b.1 b.2
    exact IsonormalCommonLaw.series_pair_mem D e basis K _ _
      (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D basis T hT b.1 b.2)
      (FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
        D' basis T hT b.1 b.2)
  refine IsonormalCommonLaw.joint_law_versions D e (V D) (V D') hs _ _ ?_ ?_ ?_ ?_
  · intro b
    exact (FundamentalColoredJoint.measurable_field μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis).comp (measurable_const.prodMk measurable_id)
  · intro b
    exact (measurable_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a ha).comp
      (measurable_const.prodMk measurable_id)
  · intro b
    exact FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
      ⟨(T,b),hT⟩
  · intro b
    exact FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D' basis
      ⟨(T,b),hT⟩

theorem mean (a : ℝ) (ha : 0 ≤ a) (b : Parameter X) :
    (∫ ω, Z a ha (b,ω) ∂P) = p b.val.1 b.val.2.1 b.val.2.2 :=
  FundamentalColoredMean.mean_field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    (Shift a ha) basis b

local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- The same structural moment majorant holds simultaneously for all deterministic starts. -/
theorem moment (q : ℝ) (hq : 1 ≤ q) :
    ∃ A E : ℝ, 0 < A ∧ 0 < E ∧ ∀ a : ℝ, ∀ ha : 0 ≤ a, ∀ b : Parameter X,
      MemLp (fun ω ↦ Z a ha (b,ω)) (ENNReal.ofReal q) P ∧
      lpNorm (fun ω ↦ Z a ha (b,ω)) (ENNReal.ofReal q) P ≤
        A*Real.exp (E*b.val.1)*p (σ*b.val.1) b.val.2.1 b.val.2.2 := by
  obtain ⟨A,E,hA,hE,h⟩ := FundamentalColoredSum.lpNorm_value μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis q hq
  refine ⟨A,E,hA,hE,?_⟩
  intro a ha b
  let T := b.val.1
  let z := b.val.2
  have hL := (stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a ha
    T b.property).comp (measurable_pi_apply z)
  have he := FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis b
  have hv := h T b.property z.1 z.2
  refine ⟨hL.memLp_snd (hv.1.ae_eq he.symm),?_⟩
  have hn := (hL.eLpNorm_eq (ENNReal.ofReal q)).symm.trans
    (eLpNorm_congr_ae he)
  exact (congrArg ENNReal.toReal hn).le.trans hv.2

end BCCK.FundamentalColoredInterval
