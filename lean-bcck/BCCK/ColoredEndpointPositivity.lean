module
public import BCCK.FundamentalColoredInterval
public import BCCK.ColoredCompositionAE
public import BCCK.FundamentalColoredColumnNonneg

/-! # Nonnegative version of every original colored endpoint kernel -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredEndpointPositivity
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
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hβ : 0 ≤ β)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "Shift" => fun b hb ↦ IsonormalTimeTransport.data D (J b hb)
local notation "Z" => fun d ↦ FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu d basis
local notation "ZF" => FundamentalColoredInterval.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- The colored midpoint flow makes the original fixed-pair value nonnegative almost surely. -/
theorem initial_ae_nonneg (T : ℝ) (hT : 0 < T) (x y : X) :
    ∀ᵐ ω ∂P, 0 ≤ Z D (⟨(T,(x,y)),hT⟩,ω) := by
  let a : ℝ≥0 := ⟨T/2,by positivity⟩
  have ha : 0 < (a:ℝ) := half_pos hT
  have haT : (a:ℝ) < T := by change T/2 < T; linarith
  let b : ℝ≥0 := ⟨T-a,(sub_pos.mpr haT).le⟩
  have hb : 0 < (b:ℝ) := sub_pos.mpr haT
  have hrow := FundamentalColoredNonneg.row_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu (Shift a ha.le) basis b hb x (hstart x)
  have hcol := FundamentalColoredColumnNonneg.column_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a ha y (hstart y)
  have hflow := (ColoredCompositionAE.initial μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a T ha haT x y).2

  filter_upwards [hrow,hcol,hflow] with ω hrow hcol hflow
  rw [hflow]
  apply integral_nonneg_of_ae
  filter_upwards [hrow,hcol] with z hz hx
  exact mul_nonneg hz hx

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Every shifted fixed endpoint is original almost surely nonnegative. -/
theorem interval_ae_nonneg (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) (x y : X) :
    ∀ᵐ ω ∂P, 0 ≤ ZF a ha (⟨(T,(x,y)),hT⟩,ω) :=
  initial_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart
    β r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu (Shift a ha) basis T hT x y

/-- The chosen pointwise nonnegative part of the original jointly measurable field. -/
def nonnegative (a : ℝ) (ha : 0 ≤ a) (q : Parameter X × Ω) : ℝ := max 0 (ZF a ha q)

include s hB hp hlaw hadapt hsmp hstart hβ in
/-- Taking positive parts preserves the original field at each fixed endpoint pair. -/
theorem nonnegative_ae (a T : ℝ) (ha : 0 ≤ a) (hT : 0 < T) (x y : X) :
    (fun ω ↦ nonnegative μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a ha
      (⟨(T,(x,y)),hT⟩,ω)) =ᵐ[P] (fun ω ↦ ZF a ha (⟨(T,(x,y)),hT⟩,ω)) := by
  filter_upwards [interval_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp hstart β
    r dw c C hdw hc hC γ hγ h2γr hD hβ hl hu D basis a T ha hT x y] with ω hω
  exact max_eq_right hω

/-- The nonnegative field is jointly measurable. -/
theorem measurable_nonnegative (a : ℝ) (ha : 0 ≤ a) :
    Measurable (nonnegative μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a ha) :=
  measurable_const.max (FundamentalColoredInterval.measurable_field μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a ha)

end BCCK.ColoredEndpointPositivity
