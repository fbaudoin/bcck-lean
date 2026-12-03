module
public import BCCK.FundamentalSpatialTensor
/-! # All-degree original white endpoint coefficient reconstruction

Genuine zero and positive tensor Bochner integrals pass through the original
Wiener maps. A proved family identity identifies exactly the existing source
coefficients, with the same original measure, noise and probability space.
-/
@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalSpatialIntegral
/-- A family is reconstructed by its genuine zero and successor identities. -/
theorem zero_succ_family_eq {E : ℕ → Type*} {V : Type*}
    (F : ℕ → V) (J : (n : ℕ) → E n → V) (z : E 0) (S : (n : ℕ) → E (n+1))
    (h0 : F 0 = J 0 z) (hS : ∀ n, F (n+1) = J (n+1) (S n)) :
    F = (fun n ↦ J n (match n with | 0 => z | m+1 => S m)) := by
  funext n
  cases n with
  | zero => exact h0
  | succ n => exact hS n

/-- A bounded linear map preserves a genuine weighted Bochner integral. -/
theorem integral_smul_map {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ν : Measure A) (J : E →L[ℝ] F) (G : A → E) (f : A → ℝ)
    (h : Integrable (fun a ↦ f a • G a) ν) :
    (∫ a, f a • J (G a) ∂ν) = J (∫ a, f a • G a ∂ν) := by
  rw [← J.integral_comp_comm h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun a ↦ (J.map_smul (f a) _).symm)

/-- Vector reconstruction passes through the map before specializing concrete kernels. -/
theorem integral_smul_map_eq {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ν : Measure A) (J : E →L[ℝ] F) (G : A → E) (f : A → ℝ)
    (h : Integrable (fun a ↦ f a • G a) ν) (v : E)
    (hv : v = ∫ a, f a • G a ∂ν) :
    (∫ a, f a • J (G a) ∂ν) = J v :=
  (integral_smul_map ν J G f h).trans (congrArg J hv.symm)

/-- The same map preserves the actual weighted Bochner integrability. -/
theorem integrable_smul_map {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure A) (J : E →L[ℝ] F) (G : A → E) (f : A → ℝ)
    (h : Integrable (fun a ↦ f a • G a) ν) :
    Integrable (fun a ↦ f a • J (G a)) ν :=
  (J.integrable_comp h).congr (Filter.Eventually.of_forall (fun a ↦ J.map_smul (f a) _))
end BCCK.FundamentalSpatialIntegral

namespace BCCK.FundamentalSpatialIntegral
open FundamentalSpatialTensor
open PAM.OrderedWienerTensor
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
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
local notation "H" => WhiteNoiseSpace.Space μ
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

variable (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)
local notation "v₀" => HeatInitialProfile.value μ p f
local notation "S" => WhiteHeatKernelSource.kernelTensor μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb

include hdw hl D basis hf hb in
/-- Degree zero recovers the same original deterministic initial heat profile tensor. -/
theorem integral_kernel_zero (T : ℝ) (hT : 0 < T) (x : X) :
    PAM.OrderedWienerFull.scalarKernel H (v₀ T x) = ∫ y, f y • K 0 T hT x y ∂μ := by
  let ν := WhiteHeatChainMeasure.tuple μ 0
  let L : SymmetricPower H 0 →ₗᵢ[ℝ] Lp ℝ 2 ν :=
    (WhiteHeatTensor.equivalence μ 0).toLinearIsometry.comp
      (symmetricSubmodule H 0).subtypeₗᵢ
  let F : X × (Fin 0 → ℝ × X) → ℝ := fun q ↦ f q.1 *
    WhiteTensorAveraging.scalarAverage 0 (FundamentalKernel.ordered p β T x q.1) q.2
  have hInt := integrable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f hf hb 0 T hT x
  have hMeas : Measurable F := measurable_weighted_average μ p heat β f hf 0 T x
  have hRep := IsometricPriorIntegral.smul_representative μ ν L
    (fun y ↦ K 0 T hT x y)
    (fun y w ↦ WhiteTensorAveraging.scalarAverage 0 (FundamentalKernel.ordered p β T x y) w) f
    (Filter.Eventually.of_forall (fun y ↦ FundamentalWhiteTensor.kernel_ae μ p β heat r C
      hr hr1 hC.le ub 0 T hT x y))
  have hSec : ∀ᵐ w ∂ν, Integrable (fun y ↦ F (y,w)) μ :=
    Filter.Eventually.of_forall (fun w ↦
      FundamentalSpatialScalar.integrable_average μ p β f heat.mass hb 0 w T hT x)
  have hAvg (w : Fin 0 → ℝ × X) : WhiteTensorAveraging.scalarAverage 0
      (fun v ↦ WhiteHeatChainRecursion.chain p v₀ β 0 v T x) w = v₀ T x := by
    simp [WhiteTensorAveraging.scalarAverage,WhiteHeatChainRecursion.chain]
  have hSrc := FundamentalWhiteZero.scalar_ae μ (v₀ T x)
  have hVal := hSrc.trans (Filter.Eventually.of_forall (fun w ↦
    ((FundamentalSpatialScalar.integral_average μ p β f heat.mass hb
      0 w T hT x).trans (hAvg w)).symm))
  exact IsometricPriorIntegral.eq_weighted_integral μ ν L _
    (fun y ↦ K 0 T hT x y) f F hInt hMeas hRep hSec hVal

include hdw hl hf hb in
/-- Each original endpoint stochastic coefficient is genuinely spatially Bochner-integrable. -/
theorem integrable_term (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Integrable (fun y ↦ f y • I n T hT x y) μ := by
  exact integrable_smul_map μ (HilbertWienerTransport.integral D basis n)
    (fun y ↦ K n T hT x y) f
    (integrable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f hf hb n T hT x)


include hdw hl in
/-- The actual original positive homogeneous integral commutes with spatial reconstruction. -/
abbrev integral_term_positive (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  integral_smul_map_eq μ (HilbertWienerTransport.integral D basis (n+1))
    (fun y ↦ K (n+1) T hT x y) f
    (integrable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f hf hb (n+1) T hT x)
    (S n T hT x)
    (integral_kernel_positive μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f hf hb n T hT x)

include hdw hl hf hb in
/-- The original zero homogeneous integral commutes with the genuine initial heat average. -/
theorem integral_term_zero (T : ℝ) (hT : 0 < T) (x : X) :
    (∫ y, f y • I 0 T hT x y ∂μ) =
      HilbertWienerTransport.integral D basis 0
        (PAM.OrderedWienerFull.scalarKernel H (v₀ T x)) := by
  let J := HilbertWienerTransport.integral D basis 0
  have hInt := integrable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    f hf hb 0 T hT x
  have hK := integral_kernel_zero μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f hf hb T hT x
  exact (integral_smul_map μ J (fun y ↦ K 0 T hT x y) f hInt).trans
    (congrArg J hK.symm)


omit [BorelSpace X] [SecondCountableTopology X] in
/-- The endpoint integral notation retains the actual original homogeneous map. -/
theorem term_eq_integral (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    I n T hT x y = HilbertWienerTransport.integral D basis n (K n T hT x y) := rfl

/-- The complete coefficient family retains its exact zero and successor source kernels. -/
abbrev integral_term_family_eq (T : ℝ) (hT : 0 < T) (x : X) :=
  zero_succ_family_eq (fun n ↦ ∫ y, f y • HilbertWienerTransport.integral D basis n
      (K n T hT x y) ∂μ)
    (fun n (v : HilbertWienerTransport.Kernel (Lp ℝ 2 μ) n) ↦
      HilbertWienerTransport.integral D basis n v)
    (PAM.OrderedWienerFull.scalarKernel H (v₀ T x)) (fun n ↦ S n T hT x)
    (integral_term_zero μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis f hf hb T hT x)
    (fun n ↦ integral_term_positive μ p heat β r dw c C hdw hc hC hr hr1 hl hu
      D basis f hf hb n T hT x)

include hdw hl in
/-- The family identity uses precisely the existing original source coefficient API. -/
theorem integral_term_family (T : ℝ) (hT : 0 < T) (x : X) :
    (fun n ↦ ∫ y, f y • HilbertWienerTransport.integral D basis n (K n T hT x y) ∂μ) =
      (fun n ↦ HilbertWienerTransport.integral D basis n
      (WhiteSourceChaosSum.kernels μ p heat.measurable heat.nonneg heat.mass heat.symmetric
        heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb T hT x n)) := by
  have hNat : (fun n ↦ HilbertWienerTransport.integral D basis n
      (WhiteSourceChaosSum.kernels μ p heat.measurable heat.nonneg heat.mass heat.symmetric
        heat.chapman r C (fun t ht x ↦ ub t ht x x) hr1 hC.le β f hf hb T hT x n)) =
      (fun n ↦ HilbertWienerTransport.integral D basis n
        (match n with
        | 0 => PAM.OrderedWienerFull.scalarKernel H (v₀ T x)
        | m+1 => S m T hT x)) := by
    funext n
    cases n <;> rfl
  exact (integral_term_family_eq μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    f hf hb T hT x).trans hNat.symm

end BCCK.FundamentalSpatialIntegral
