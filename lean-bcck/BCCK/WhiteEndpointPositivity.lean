module
public import BCCK.WhiteCompositionAE
public import BCCK.FundamentalWhiteColumnNonneg

/-! # Nonnegative version of every original white endpoint kernel -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteEndpointPositivity
open FundamentalWhiteJoint

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)
local notation "Shift" => fun b hb ↦ IsonormalTimeTransport.data D (J b hb)
local notation "Z" => fun d ↦ FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu d basis
local notation "ZF" => FundamentalWhiteInterval.field μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis

include s hB hp hlaw hadapt hsmp hstart in
/-- The white midpoint flow makes the original fixed-pair value nonnegative almost surely. -/
theorem initial_ae_nonneg (T : ℝ) (hT : 0 < T) (x y : X) :
    ∀ᵐ ω ∂P, 0 ≤ Z D (⟨(T,(x,y)),hT⟩,ω) := by
  let a : ℝ≥0 := ⟨T/2,by positivity⟩
  have ha : 0 < (a:ℝ) := half_pos hT
  have haT : (a:ℝ) < T := by change T/2 < T; linarith
  let b : ℝ≥0 := ⟨T-a,(sub_pos.mpr haT).le⟩
  have hb : 0 < (b:ℝ) := sub_pos.mpr haT
  have hrow := FundamentalWhiteNonneg.row_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC hr hr1 hl hu (Shift a ha.le) basis b hb x (hstart x)
  have hcol := FundamentalWhiteColumnNonneg.column_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC hr hr1 hl hu D basis a ha y (hstart y)
  have hflow := (WhiteCompositionAE.initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x y).2
  filter_upwards [hrow,hcol,hflow] with ω hrow hcol hflow
  rw [hflow]
  apply integral_nonneg_of_ae
  filter_upwards [hrow,hcol] with z hz hx
  exact mul_nonneg hz hx

include s hB hp hlaw hadapt hsmp hstart in
/-- Every shifted fixed endpoint is original almost surely nonnegative. -/
theorem interval_ae_nonneg (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) (x y : X) :
    ∀ᵐ ω ∂P, 0 ≤ ZF a ha (⟨(T,(x,y)),hT⟩,ω) :=
  initial_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC hr hr1 hl hu (Shift a ha) basis T hT x y

/-- The pointwise positive part is an original jointly measurable nonnegative version. -/
def nonnegative (a : ℝ) (ha : 0 ≤ a) (q : Parameter X × Ω) : ℝ := max 0 (ZF a ha q)

include s hB hp hlaw hadapt hsmp hstart in
/-- Taking the positive part preserves every original fixed endpoint. -/
theorem nonnegative_ae (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) (x y : X) :
    (fun ω ↦ nonnegative μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha
      (⟨(T,(x,y)),hT⟩,ω)) =ᵐ[P] (fun ω ↦ ZF a ha (⟨(T,(x,y)),hT⟩,ω)) := by
  filter_upwards [interval_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha hT x y] with ω hω
  exact max_eq_right hω
/-- The nonnegative version is jointly measurable on the same original product. -/
theorem measurable_nonnegative (a : ℝ) (ha : 0 ≤ a) :
    Measurable (nonnegative μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha) :=
  measurable_const.max (FundamentalWhiteInterval.measurable_field μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis a ha)
end BCCK.WhiteEndpointPositivity
