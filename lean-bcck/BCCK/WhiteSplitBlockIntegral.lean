module
public import BCCK.WhiteSplitCutTensor
public import BCCK.WhiteEndpointBlockIntegrability
public import BCCK.IsometricPriorIntegral

/-! # Actual spatial integration of white split tensors matches each original cut tensor -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteSplitBlockIntegral
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))

/-- The literal product of two original ordered endpoint kernels on the shared spatial point. -/
def raw (n m : ℕ) (a T : ℝ) (x y : X) (q : X × (Fin (n+m) → ℝ × X)) : ℝ :=
  FundamentalKernel.ordered p β (T-a) x q.1 (ChainSplitCoordinates.late a q.2) *
    FundamentalKernel.ordered p β a q.1 y (ChainSplitCoordinates.early q.2)

include hp in
/-- The actual split coefficient is jointly measurable on the original spatial/time-space domain. -/
theorem measurable_raw (n m : ℕ) (a T : ℝ) (x y : X) : Measurable (raw p β n m a T x y) := by
  have he : Measurable (fun q : X × (Fin (n+m) → ℝ × X) ↦
      ((a,(q.1,y)),ChainSplitCoordinates.early (n := n) (m := m) q.2)) := by
    apply (measurable_const.prodMk (measurable_fst.prodMk measurable_const)).prodMk
    exact Measurable.of_eval (fun i ↦ (measurable_pi_apply (i.castAdd m)).comp measurable_snd)
  have hl : Measurable (fun q : X × (Fin (n+m) → ℝ × X) ↦
      ((T-a,(x,q.1)),ChainSplitCoordinates.late (n := n) (m := m) a q.2)) := by
    apply (measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
    apply Measurable.of_eval
    intro j
    simp only [ChainSplitCoordinates.late]
    fun_prop
  exact ((FundamentalWhiteJoint.measurable_ordered p β hp m).comp hl).mul
    ((FundamentalWhiteJoint.measurable_ordered p β hp n).comp he)

variable {Ω : Type*} [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (heat : SourceHeatKernelProperties.Properties μ p)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "V" => WhiteNoiseSpace.Space μ
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "B" => WhiteEndpointBlockTensor.block μ p heat β r C hr hr1 hC.le ub
local notation "Cut" => WhiteSplitCutTensor.cut μ p heat β r C hr hr1 hC.le ub
local notation "W" => WhiteHeatTensor.equivalence μ
local notation "M" => WhiteHeatChainMeasure.tuple μ

include D basis hl hdw in
/-- The actual spatially averaged split block is exactly its original strict-cut tensor. -/
theorem integral_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    (∫ z, B n m a T ha haT x y z ∂μ) = Cut a T (ha.trans haT) x y (⟨n,by omega⟩ : Fin (n+m+1)) := by
  let f := raw p β n m a T x y
  have hI := WhiteEndpointBlockIntegrability.integrable_block μ p heat β r dw c C hdw hc hC
    hr hr1 hl hu D basis n m a T ha haT x y
  have hmeas := measurable_raw p β heat.measurable n m a T x y
  have hrep := ae_of_all μ (fun z ↦ WhiteEndpointBlockTensor.block_ae μ p heat β r C hr hr1 hC.le ub
    n m a T ha haT x y z)
  have hsec : ∀ᵐ w ∂M (n+m), Integrable (fun z ↦ f (z,w)) μ :=
    ae_of_all _ (fun w ↦ (ChainSplitCoordinates.integral_windowed μ p heat.chapman (n := n) (m := m)
      β a T ha haT x y w).1)
  have hv := (WhiteSplitCutTensor.cut_ae μ p heat β r C hr hr1 hC.le ub a T (ha.trans haT) x y
    (⟨n,by omega⟩ : Fin (n+m+1))).trans (ae_of_all _ (fun w ↦
      (ChainSplitCoordinates.integral_windowed μ p heat.chapman (n := n) (m := m)
        β a T ha haT x y w).2.symm))
  symm
  exact IsometricPriorIntegral.eq_integral_of_representatives μ (M (n+m)) (W (n+m)).toLinearIsometry
    _ (B n m a T ha haT x y) f hI hmeas hrep hsec hv
end BCCK.WhiteSplitBlockIntegral
