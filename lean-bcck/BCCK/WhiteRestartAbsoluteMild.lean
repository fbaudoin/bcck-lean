module
public import BCCK.WhiteRestartMild
public import BCCK.WhiteRestartTranslation

/-! The same-noise white bounded restart equation at every original start. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteRestartAbsoluteMild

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


local notation "DF" => WhiteCanonicalRestartFields.directField μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "CF" => WhiteCanonicalRestartFields.composedField μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "G" => WhiteCanonicalRestartFields.initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis

/-- The canonical white direct kernel satisfies the literal original post-restart mild
equation at every nonnegative absolute start and every bounded terminal window. -/
theorem direct (b a B : ℝ) (hb : 0 ≤ b) (ha : b < a) (hB : a < B) (y : X) :
    WhiteBoundedRestart.Solves μ p D basis β a B (DF b a B hb ha hB y) (G b a hb ha y) := by
  lift b to ℝ≥0 using hb
  let D' := IsonormalTimeTransport.data D (TemporalExtension.shift (b:ℝ) b.property)
  have h := WhiteRestartMild.direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D' basis
    (a-(b:ℝ)) (B-(b:ℝ)) (sub_pos.mpr ha) (sub_lt_sub_right hB _) y
  exact WhiteRestartTranslation.solves_absolute μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    b a B ha hB y h

/-- The actual composed white field satisfies the same literal mild equation. -/
theorem composed (b a B : ℝ) (hb : 0 ≤ b) (ha : b < a) (hB : a < B) (y : X) :
    WhiteBoundedRestart.Solves μ p D basis β a B (CF b a B hb ha hB y) (G b a hb ha y) :=
  (WhiteCanonicalRestartFields.solves_iff μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b a B hb ha hB y).mp
    (direct μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis b a B hb ha hB y)

end BCCK.WhiteRestartAbsoluteMild
