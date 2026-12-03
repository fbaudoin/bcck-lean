module
public import BCCK.WhiteRestartAbsoluteMild

/-! The literal original white source restart equations at every terminal point. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartSourceBoth

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "DF" => WhiteCanonicalRestartFields.direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "CF" => WhiteCanonicalRestartFields.composed μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "G" => WhiteCanonicalRestartFields.initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "W" => WhiteScalarTerms.value basis

/-- The same actual original random-profile mild equation for each of the two
canonical white fields in the source proof, for each 0 ≤ r < s < t. -/
theorem terminal (b a : ℝ) (hb : 0 ≤ b) (ha : b < a) (T : ℝ≥0) (hT : a < (T:ℝ))
    (x y : X) :
    let Equ := fun f : (ℝ × Ω) × X → ℝ ↦ ∃ e : WhiteScalarTerms.Term μ D,
      e.horizon = T ∧
        e.field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) f ∧
        (fun ω ↦ f (((T:ℝ),ω),x)) =ᵐ[P]
          (fun ω ↦ BoundedRestartField.heatInitial μ p (G b a hb ha y) a T x ω + β*W e ω)
    Equ (DF b a hb ha y) ∧ Equ (CF b a hb ha y) := by
  let B := (T:ℝ)+1
  have hB : a < B := hT.trans (lt_add_one _)
  have hm : (T:ℝ) ∈ Ioc a B := ⟨hT, (lt_add_one _).le⟩
  exact ⟨WhiteRestartAbsoluteMild.direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
      b a B hb ha hB y T hm x,
    WhiteRestartAbsoluteMild.composed μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
      b a B hb ha hB y T hm x⟩

end BCCK.WhiteRestartSourceBoth
