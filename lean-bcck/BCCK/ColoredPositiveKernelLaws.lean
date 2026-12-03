module
public import BCCK.FundamentalColoredProfileIndependence
public import BCCK.KernelProfilePositivePart
public import BCCK.TemporalShiftComposition

/-! # Original clipped colored profile laws on deterministic intervals -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredPositiveKernelLaws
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
variable {A : Type*} [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
  (ν : Measure A) [SFinite ν] (b : A → X × X) (hb : Measurable b)
local notation "F" => fun d b T hT ↦ FundamentalColoredProfileLaw.endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b T hT
local notation "MF" => fun d b hb T hT ↦ FundamentalColoredProfileLaw.measurable_endpoint μ p heat β r dw c C
  hdw hc hC γ hγ h2γr hD hl hu d basis b hb T hT
local notation "Prof" => fun d b hb T hT ↦ KernelProfileLaw.profile ν (fun q ↦ max 0 (F d b T hT q))
  (measurable_const.max (MF d b hb T hT))

include hb in
/-- Stationarity of the actual positive kernel on every measurable endpoint selection. -/
theorem stationary (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) :
    @IdentDistrib Ω Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (Prof (D' (J 0 le_rfl)) b hb T hT) (Prof (D' (J a ha)) b hb T hT) P P := by
  rw [TemporalShiftComposition.shift_zero,TemporalShiftComposition.data_id]
  exact KernelProfilePositivePart.identDistrib ν (F D b T hT) (MF D b hb T hT)
    (F (D' (J a ha)) b T hT) (MF (D' (J a ha)) b hb T hT) P P
    (FundamentalColoredProfileLaw.stationary μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis ν b hb a ha T hT)

include hb in
/-- The actual positive kernel retains whole-kernel and fixed row/column reversal laws. -/
theorem reversal (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) :
    @IdentDistrib Ω Ω (Lp ℝ 2 (KernelProfileLaw.finiteMeasure ν)) _ _ (borel _)
      (Prof (D' (J a ha)) b hb T hT)
      (Prof (D' (J a ha)) (Prod.swap ∘ b) (measurable_swap.comp hb) T hT) P P := by
  let d := D' (J a ha)
  exact KernelProfilePositivePart.identDistrib ν (F d b T hT) (MF d b hb T hT)
    (F d (Prod.swap ∘ b) T hT) (MF d (Prod.swap ∘ b) (measurable_swap.comp hb) T hT) P P
    (FundamentalColoredProfileLaw.reversal μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      d basis ν b hb T hT)

local notation "ρ" => μ.prod μ

/-- Genuine nonnegative colored kernel profiles on disjoint deterministic intervals are independent. -/
theorem independent {I : Type*} (a T : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hT : ∀ i, 0 < T i)
    (hdis : Pairwise (fun i j ↦ Disjoint (Ioo (a i) (a i+T i)) (Ioo (a j) (a j+T j)))) :
    @iIndepFun Ω I _ (fun _ ↦ ↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ)))
      (fun _ ↦ borel _) (fun i ↦ KernelProfileLaw.profile ρ
        (fun q ↦ max 0 (F (D' (J (a i) (ha i))) id (T i) (hT i) q))
        (measurable_const.max (MF (D' (J (a i) (ha i))) id measurable_id (T i) (hT i)))) P := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  borelize (↥(Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ)))
  have hp : Measurable (fun v : Lp ℝ 2 (KernelProfileLaw.finiteMeasure ρ) ↦ Lp.posPart v) :=
    Lp.continuous_posPart.measurable
  have hi := FundamentalColoredProfileIndependence.independent μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a T ha hT hdis
  exact (hi.comp (fun _ ↦ Lp.posPart) (fun _ ↦ hp)).congr
    (fun i ↦ ae_of_all P (fun ω ↦ (KernelProfilePositivePart.profile ρ
      (F (D' (J (a i) (ha i))) id (T i) (hT i))
      (MF (D' (J (a i) (ha i))) id measurable_id (T i) (hT i)) ω).symm))
end BCCK.ColoredPositiveKernelLaws
