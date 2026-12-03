module
public import BCCK.SupportedLpSeries
public import BCCK.FundamentalWindowSupport
public import BCCK.FundamentalWhiteInterval

/-! # Actual original white endpoint terms as supported L² series -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteSupportedEndpointTerms
open PAM.OrderedWienerTensor
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X]
  [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)
local notation "I" => fun d ↦ FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu d basis
local notation "Val" => fun d ↦ FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu d basis

/-- The original zero-start coefficient belongs to the literal strict-window sigma subspace. -/
theorem initial_mem (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    I D n t ht x y ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo 0 t)) 2 P := by
  obtain ⟨g,hg⟩ := TemporalWindowTensor.exists_symmetric (Lp ℝ 2 μ) (Ioo 0 t) measurableSet_Ioo n
    (K n t ht x y) (FundamentalWindowSupport.white_sections p β μ heat r C hC.le ub hr hr1 n t ht x y)
  have h := SupportedWienerSigma.integral_supported_mem D basis (Ioo 0 t) n g
  have hEq : HilbertWienerTransport.integral D basis n
      (HilbertTensorTransport.symmetricMap (Submodule.subtypeₗᵢ (TemporalNoise.supported (H := Lp ℝ 2 μ) (Ioo 0 t))) n g) =
      I D n t ht x y := congrArg (HilbertWienerTransport.integral D basis n) hg
  exact (congrArg (fun q : Lp ℝ 2 P ↦ q ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo 0 t)) 2 P) hEq).mp h

/-- The actual shifted coefficient belongs to the literal same-original-noise interval subspace. -/
theorem shifted_mem (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    I (IsonormalTimeTransport.data D (J a ha)) n t ht x y ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo a (a+t))) 2 P :=
  ShiftedWienerSupport.shifted_mem D basis a ha t n (K n t ht x y)
    (FundamentalWindowSupport.white_sections p β μ heat r C hC.le ub hr hr1 n t ht x y)

include hdw hl in
/-- The complete original zero-start endpoint sum has the same original support sigma algebra. -/
theorem value_initial_mem (t : ℝ) (ht : 0 < t) (x y : X) :
    Val D t ht x y ∈ lpMeas ℝ ℝ (D.supportedSigma (Ioo 0 t)) 2 P := by
  have h := ShiftedWienerSupport.sum_mem D 0 t (fun n ↦ I D n t ht x y) (Val D t ht x y)
    (fun n ↦ by simpa only [zero_add] using
      initial_mem μ p heat β r dw c C hc hC hr hr1 hu D basis n t ht x y)
    (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis t ht x y)
  simpa only [zero_add] using h

include hdw hl in
/-- The complete actual shifted endpoint sum has the original interval sigma algebra. -/
theorem value_shifted_mem (a : ℝ) (ha : 0 ≤ a) (t : ℝ) (ht : 0 < t) (x y : X) :
    Val (IsonormalTimeTransport.data D (J a ha)) t ht x y ∈
      lpMeas ℝ ℝ (D.supportedSigma (Ioo a (a+t))) 2 P := by
  let d := IsonormalTimeTransport.data D (J a ha)
  exact ShiftedWienerSupport.sum_mem D a t (fun n ↦ I d n t ht x y) (Val d t ht x y)
    (fun n ↦ shifted_mem μ p heat β r dw c C hc hC hr hr1 hu D basis a ha n t ht x y)
    (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu d basis t ht x y)
end BCCK.WhiteSupportedEndpointTerms
