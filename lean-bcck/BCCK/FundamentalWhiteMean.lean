module
public import BCCK.FundamentalWhiteJoint
public import BCCK.FundamentalWhiteZero
public import BCCK.SourceWienerCentering

/-! # The exact original expectation of the white endpoint field -/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalWhiteMean
open FundamentalWhiteNorm

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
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

local notation "I" => term μ p heat β r dw c C hc hC hr hr1 hu D basis

include hdw hl in
theorem mean_value (t : ℝ) (ht : 0 < t) (x y : X) :
    (∫ ω, FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis t ht x y ω ∂P) =
      p t x y := by
  let F := FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis t ht x y
  let hU := uniform_upper p r dw c C hc hC hu
  let g := fun n ↦ FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le hU n t ht x y
  have h := FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu
    D basis t ht x y
  have hg := SourceWienerCentering.coefficient_eq_expectation D basis g F h
  have hz := FundamentalWhiteZero.kernel_zero μ p β heat r C hr hr1 hC.le hU t ht x y
  rw [show g 0 = _ from hz] at hg
  exact hg.symm.trans (PAM.OrderedWienerFull.scalar_coe _ _)

variable [BorelSpace X] [SecondCountableTopology X]

include hdw hl in
theorem mean_field (a : FundamentalWhiteJoint.Parameter X) :
    (∫ ω, FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu D basis (a,ω) ∂P) =
      p a.val.1 a.val.2.1 a.val.2.2 :=
  (integral_congr_ae (FundamentalWhiteJoint.field_ae p β μ heat r dw c C hdw hc hC hr hr1 hl hu
    D basis a)).trans (mean_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
      a.val.1 a.property a.val.2.1 a.val.2.2)

end BCCK.FundamentalWhiteMean
