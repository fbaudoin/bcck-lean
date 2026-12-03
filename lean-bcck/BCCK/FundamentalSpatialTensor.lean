module
public import BCCK.FundamentalSpatialScalar
public import BCCK.FundamentalWhiteJoint
public import BCCK.FundamentalWhiteZero
public import BCCK.WhiteSourceChaosSum
public import BCCK.WhiteTensorAveraging
public import BCCK.IsometricPriorIntegral

/-! # Genuine spatial Bochner reconstruction of positive white endpoint tensors

The original essential bound and actual heat-profile majorant prove Bochner
integrability on possibly infinite spatial measure. Actual scalar representatives
and the original tensor isometry then recover each source symmetric coefficient.
Degree zero and transport through the original Wiener integral are separate.
-/
@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalSpatialTensor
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

/-- The genuine spatial slice of the already proved measurable endpoint family. -/
abbrev stronglyMeasurable_kernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  (FundamentalWhiteJoint.stronglyMeasurable_kernel p β μ heat r dw c C
    hc hC hr hr1 hu n).comp_measurable
      (show Measurable (fun y : X ↦ (⟨(T,(x,y)),hT⟩ : FundamentalWhiteJoint.Parameter X))
        from by fun_prop)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The actual factorial integral dominates its unscaled symmetric tensor norm. -/
theorem norm_kernel_le_term (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ‖K n T hT x y‖ ≤ ‖I n T hT x y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [FundamentalWhiteNorm.term,HilbertWienerTransport.norm_integral_sq]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.factorial_pos n)))

include hdw hl D basis in
/-- The original bounded measurable initial profile is Bochner-integrable against each tensor. -/
theorem integrable_kernel (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)
    (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Integrable (fun y ↦ f y • K n T hT x y) μ := by
  obtain ⟨A,E,_,_,h⟩ := FundamentalWhiteSeries.summable_norm μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis 2 one_le_two
  let M := A*Real.exp (E*T)
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hmajor := (HeatInitialProfile.integrable μ p heat.mass f hb
    (σ*T) (mul_pos hσ hT) x).norm.const_mul M
  apply hmajor.mono' ((hf.stronglyMeasurable.smul
    (stronglyMeasurable_kernel μ p heat β r dw c C hc hC hr hr1 hu n T hT x)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro y
  have hn : ‖I n T hT x y‖ ≤ ∑' k, lpNorm (I k T hT x y) (ENNReal.ofReal 2) P := by
    have hn := (h T hT x y).2.1.le_tsum n (fun k _ ↦ lpNorm_nonneg)
    simpa only [ENNReal.ofReal_ofNat,lpNorm,Lp.norm_def] using hn
  have hk := (norm_kernel_le_term μ p heat β r dw c C hc hC hr hr1 hu D basis n T hT x y).trans
    (hn.trans (h T hT x y).2.2)
  change ‖f y • K n T hT x y‖ ≤ M*‖p (σ*T) x y*f y‖
  calc
    _ = |f y| * ‖K n T hT x y‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ |f y| * (M*p (σ*T) x y) := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = _ := by
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (heat.nonneg _ (mul_pos hσ hT) x y)]
      ring

end BCCK.FundamentalSpatialTensor

namespace BCCK.FundamentalSpatialTensor
open PAM.OrderedWienerTensor

/-- Representative transport is proved before specializing any completed tensor. -/
theorem representatives_of_eq {A E : Type*} [MeasurableSpace A] (ν : Measure A)
    (L : E → A → ℝ) (v w : E) (he : v = w) (F : A → ℝ)
    (hr : L w =ᵐ[ν] F) : L v =ᵐ[ν] F := he ▸ hr

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x, p t x x ≤ C*t^(-r))
  (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)
local notation "v₀" => HeatInitialProfile.value μ p f
local notation "H" => WhiteNoiseSpace.Space μ

/-- The actual positive source coefficient retains the scalar averaged-chain representative. -/
abbrev source_average_positive_ae (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  representatives_of_eq (WhiteHeatChainMeasure.tuple μ (n+1))
    (fun z ↦ (WhiteHeatTensor.equivalence μ (n+1) z : (Fin (n+1) → ℝ × X) → ℝ))
    _ _ (WhiteTensorAveraging.Source.kernel_eq_average_ordered μ p heat.measurable
      heat.nonneg heat.mass heat.symmetric heat.chapman r C hu hr hC β f hf hb n T hT x) _
    (WhiteTensorAveraging.average_ae μ (n+1)
      (WhiteHeatKernelSource.orderedTensor μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C hu hr hC β f hf hb n T hT x)
      (WhiteHeatKernelMembership.ordered p v₀ β n T x)
      (WhiteHeatKernelSource.orderedTensor_ae μ p heat.measurable heat.nonneg heat.mass
        heat.symmetric heat.chapman r C hu hr hC β f hf hb n T hT x))

end BCCK.FundamentalSpatialTensor

namespace BCCK.FundamentalSpatialTensor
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

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
include heat hf in
/-- Joint scalar representatives of the actual weighted endpoint average. -/
theorem measurable_weighted_average (n : ℕ) (T : ℝ) (x : X) :
    Measurable (fun q : X × (Fin n → ℝ × X) ↦ f q.1 *
      WhiteTensorAveraging.scalarAverage n (FundamentalKernel.ordered p β T x q.1) q.2) := by
  classical
  unfold WhiteTensorAveraging.scalarAverage
  apply (hf.comp measurable_fst).mul
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro e _
  exact (FundamentalWhiteJoint.measurable_ordered p β heat.measurable n).comp
    (show Measurable (fun q : X × (Fin n → ℝ × X) ↦ ((T,(x,q.1)),q.2 ∘ e)) by fun_prop)

include hdw hl D basis in
/-- Spatial integration recovers the actual positive-degree source symmetric tensor. -/
theorem integral_kernel_positive (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    S n T hT x = ∫ y, f y • K (n+1) T hT x y ∂μ := by
  let ν := WhiteHeatChainMeasure.tuple μ (n+1)
  let L : SymmetricPower H (n+1) →ₗᵢ[ℝ] Lp ℝ 2 ν :=
    (WhiteHeatTensor.equivalence μ (n+1)).toLinearIsometry.comp
      (symmetricSubmodule H (n+1)).subtypeₗᵢ
  let F : X × (Fin (n+1) → ℝ × X) → ℝ := fun q ↦ f q.1 *
    WhiteTensorAveraging.scalarAverage (n+1) (FundamentalKernel.ordered p β T x q.1) q.2
  have hInt := integrable_kernel μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    f hf hb (n+1) T hT x
  have hMeas : Measurable F := measurable_weighted_average μ p heat β f hf (n+1) T x
  have hRep := IsometricPriorIntegral.smul_representative μ ν L
    (fun y ↦ K (n+1) T hT x y)
    (fun y w ↦ WhiteTensorAveraging.scalarAverage (n+1) (FundamentalKernel.ordered p β T x y) w) f
    (Filter.Eventually.of_forall (fun y ↦ FundamentalWhiteTensor.kernel_ae μ p β heat r C
      hr hr1 hC.le ub (n+1) T hT x y))
  have hSec : ∀ᵐ w ∂ν, Integrable (fun y ↦ F (y,w)) μ :=
    Filter.Eventually.of_forall (fun w ↦
    FundamentalSpatialScalar.integrable_average μ p β f heat.mass hb (n+1) w T hT x)
  have hSrc := source_average_positive_ae μ p heat β r C hr1 hC.le
    (fun t ht x ↦ ub t ht x x) f hf hb n T hT x
  have he : WhiteHeatKernelMembership.ordered p v₀ β n T x =
      (fun w ↦ WhiteHeatChainRecursion.chain p v₀ β (n+1) w T x) := by
    funext w
    exact (WhiteHeatChainRecursion.chain_eq_ordered p v₀ β n w T x).symm
  have hChain := hSrc.trans (Filter.Eventually.of_forall (fun w ↦
    congrArg (fun G ↦ WhiteTensorAveraging.scalarAverage (n+1) G w) he))
  have hVal := hChain.trans (Filter.Eventually.of_forall (fun w ↦
    (FundamentalSpatialScalar.integral_average μ p β f heat.mass hb (n+1) w T hT x).symm))
  exact IsometricPriorIntegral.eq_weighted_integral μ ν L (S n T hT x)
    (fun y ↦ K (n+1) T hT x y) f F hInt hMeas hRep hSec hVal

end BCCK.FundamentalSpatialTensor
