module
public import BCCK.FundamentalWhiteJoint
public import BCCK.JointAbsoluteSeries

/-! # The original white endpoint series converges absolutely on original samples -/

@[expose] public section
open MeasureTheory Filter Set UniformSpace
open scoped Topology ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalWhitePointwise
open FundamentalKernel FundamentalWhiteNorm
open PAM.OrderedWienerTensor

open FundamentalWhiteJoint FundamentalWhiteNorm

variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ) (β : ℝ)
variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ]
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis
set_option quotPrecheck false
local notation "u" => fun n (a : Parameter X) ↦ I n a.val.1 a.property a.val.2.1 a.val.2.2
local notation "sm" => FundamentalWhiteJoint.stronglyMeasurable_term p β μ heat r dw c C hc hC hr hr1 hu D basis
local notation "T" => JointAbsoluteSeries.term P (u) sm
local notation "F" => JointAbsoluteSeries.field P (u) sm

omit [BorelSpace X] [SecondCountableTopology X] in
include hdw hl in
/-- At every original endpoint parameter, the genuine deterministic sequence of L² norms sums. -/
theorem summable_norm (a : Parameter X) : Summable (fun n ↦ ‖(u) n a‖) := by
  obtain ⟨_,_,_,_,h⟩ := FundamentalWhiteSeries.summable_norm μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis 2 one_le_two
  simpa only [ENNReal.ofReal_ofNat,lpNorm,Lp.norm_def] using
    (h a.val.1 a.property a.val.2.1 a.val.2.2).2.1

include hdw hl in
/-- The scalar Wiener series converges absolutely at each fixed endpoint, to the existing field. -/
theorem hasSum_field (a : Parameter X) : ∀ᵐ ω ∂P,
    Summable (fun n ↦ ‖T n (a,ω)‖) ∧
      HasSum (fun n ↦ T n (a,ω)) (FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis (a,ω)) := by
  have h := JointAbsoluteSeries.hasSum_term P (u) sm a
    (summable_norm p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis a)
  filter_upwards [h,FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis a] with ω h ha
  exact ⟨h.1,ha.symm ▸ h.2⟩

include hdw hl in
/-- The jointly measurable literal absolute sum represents the existing endpoint field. -/
theorem field_ae (a : Parameter X) :
    (fun ω ↦ F (a,ω)) =ᵐ[P] fun ω ↦ FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis (a,ω) :=
  (JointAbsoluteSeries.field_ae P (u) sm a (summable_norm p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis a)).trans
    (FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis a).symm

end BCCK.FundamentalWhitePointwise
