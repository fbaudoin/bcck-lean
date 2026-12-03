module
public import BCCK.FundamentalColoredJoint
public import BCCK.JointAbsoluteSeries

/-! # The original colored endpoint series converges absolutely on original samples -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalColoredPointwise
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
open PAM.OrderedWienerTensor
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



local notation "I" => FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
set_option quotPrecheck false
local notation "u" => fun n (a : Parameter X) ↦ I n a.val.1 a.property a.val.2.1 a.val.2.2
local notation "sm" => FundamentalColoredJoint.stronglyMeasurable_term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "T" => JointAbsoluteSeries.term P (u) sm
local notation "F" => JointAbsoluteSeries.field P (u) sm

omit [BorelSpace X] [SecondCountableTopology X] in
include hdw hl in
/-- At every original endpoint parameter, the genuine deterministic sequence of L² norms sums. -/
theorem summable_norm (a : Parameter X) : Summable (fun n ↦ ‖(u) n a‖) := by
  obtain ⟨_,_,_,_,h⟩ := FundamentalColoredSeries.summable_norm μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 2 one_le_two
  simpa only [ENNReal.ofReal_ofNat,lpNorm,Lp.norm_def] using
    (h a.val.1 a.property a.val.2.1 a.val.2.2).2.1

include hdw hl in
/-- The scalar Wiener series converges absolutely at each fixed endpoint, to the existing field. -/
theorem hasSum_field (a : Parameter X) : ∀ᵐ ω ∂P,
    Summable (fun n ↦ ‖T n (a,ω)‖) ∧
      HasSum (fun n ↦ T n (a,ω)) (FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis (a,ω)) := by
  have h := JointAbsoluteSeries.hasSum_term P (u) sm a
    (summable_norm μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a)
  filter_upwards [h,FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a] with ω h ha
  exact ⟨h.1,ha.symm ▸ h.2⟩

include hdw hl in
/-- The jointly measurable literal absolute sum represents the existing endpoint field. -/
theorem field_ae (a : Parameter X) :
    (fun ω ↦ F (a,ω)) =ᵐ[P] fun ω ↦ FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis (a,ω) :=
  (JointAbsoluteSeries.field_ae P (u) sm a (summable_norm μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a)).trans
    (FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a).symm

end BCCK.FundamentalColoredPointwise
