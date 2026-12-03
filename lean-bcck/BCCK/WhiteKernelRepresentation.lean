module
public import BCCK.WhiteNonnegativeKernel

/-! # Original white solution operators are the literal nonnegative averages -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteKernelRepresentation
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

local notation "K" => WhiteNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "W" => fun (f : X → ℝ) hf hb d ↦ WhiteChaosJointField.field μ p heat.measurable
  heat.nonneg heat.mass heat.symmetric heat.chapman r C (fun t ht x ↦ ub t ht x x)
  hr1 hC.le β f hf hb d basis

include s hB hp hlaw hadapt hsmp hstart in
/-- Every bounded nonnegative initial class keeps the chosen original white solution value
after the genuine nonnegative extension on the same noise and probability space. -/
theorem representation (a t : ℝ) (ha : 0 ≤ a) (hat : a < t) (x : X)
    (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ⊤ μ)
    (h₀ : 0 ≤ᵐ[μ] f) :
    (fun ω ↦ NonnegativeKernelOperator.apply μ (K a t ha hat) (fun y ↦ ENNReal.ofReal (f y)) (x,ω))
       =ᵐ[P] fun ω ↦ ENNReal.ofReal (W f hf hb (Shift a ha) (((t-a),x),ω)) := by
  let T : ℝ≥0 := ⟨t-a,(sub_pos.mpr hat).le⟩
  have hT : 0 < (T : ℝ) := sub_pos.mpr hat
  let Z := FundamentalWhiteJoint.field p β μ heat r dw c C hdw hc hC hr hr1 hl hu (Shift a ha) basis
  have hrow := FundamentalWhiteNonneg.row_ae_nonneg μ p heat s Q B hB hp hlaw ℱ hadapt hsmp
    β r dw c C hdw hc hC hr hr1 hl hu (Shift a ha) basis T hT x (hstart x)
  have hrep := FundamentalWhiteFieldRepresentation.field_representation μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu (Shift a ha) basis f hf hb T hT x
  filter_upwards [hrow,hrep.1,hrep.2] with ω hrow hi hW
  change (∫⁻ y, ENNReal.ofReal (max 0 (Z (⟨(t-a,(x,y)),sub_pos.mpr hat⟩,ω))) * ENNReal.ofReal (f y) ∂μ)
     = ENNReal.ofReal (W f hf hb (Shift a ha) ((t-a,x),ω))
  let g (y : X) : ℝ := f y * Z (⟨(t-a,(x,y)),sub_pos.mpr hat⟩,ω)
  have hI : Integrable g μ := hi
  have hN : ∀ᵐ y ∂μ, 0 ≤ g y := by
    filter_upwards [hrow,h₀] with y hy hy'
    exact mul_nonneg hy' hy
  have hEq : W f hf hb (Shift a ha) ((t-a,x),ω) = ∫ y, g y ∂μ := hW
  calc
    _ = ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hrow,h₀] with y hy hy'
      have hz : 0 ≤ Z (⟨(t-a,(x,y)),sub_pos.mpr hat⟩,ω) := hy
      dsimp only [g]
      rw [max_eq_right hz,ENNReal.ofReal_mul hy',mul_comm]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hI hN).symm.trans
      (congrArg ENNReal.ofReal hEq.symm)
end BCCK.WhiteKernelRepresentation
