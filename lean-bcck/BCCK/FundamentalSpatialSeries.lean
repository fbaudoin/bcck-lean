module
public import BCCK.FundamentalSpatialTensor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Genuine original white endpoint series under spatial Bochner integration

The original essential initial bound and actual heat-profile majorant prove
integrability of the complete endpoint sum and dominate its entire series of
coefficient norms. The countable Bochner dominated-convergence theorem gives
its true integrated HasSum without finite spatial volume or a new envelope.
-/
@[expose] public section
open MeasureTheory Set UniformSpace Filter
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FundamentalSpatialSeries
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


local notation "V" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis
variable (f : X → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ)

/-- Actual spatial strong measurability before summing the original Wiener coefficients. -/
abbrev stronglyMeasurable_term (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :=
  (HilbertWienerTransport.integral D basis n).continuous.comp_stronglyMeasurable
    (FundamentalSpatialTensor.stronglyMeasurable_kernel μ p heat β r dw c C
      hc hC hr hr1 hu n T hT x)

/-- The actual spatial slice of the original full endpoint sum is strongly measurable. -/
abbrev stronglyMeasurable_value (T : ℝ) (hT : 0 < T) (x : X) :=
  (FundamentalWhiteJoint.stronglyMeasurable_value p β μ heat r dw c C
    hdw hc hC hr hr1 hl hu D basis).comp_measurable
      (show Measurable (fun y : X ↦ (⟨(T,(x,y)),hT⟩ : FundamentalWhiteJoint.Parameter X))
        from by fun_prop)

include hdw hl hf hb in
/-- The full original endpoint sum has genuine weighted spatial Bochner integrability. -/
theorem integrable_value (T : ℝ) (hT : 0 < T) (x : X) :
    Integrable (fun y ↦ f y • V T hT x y) μ := by
  obtain ⟨A,E,_,_,h⟩ := FundamentalWhiteSum.lpNorm_value μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis 2 one_le_two
  let M := A*Real.exp (E*T)
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hMajor := (HeatInitialProfile.integrable μ p heat.mass f hb
    (σ*T) (mul_pos hσ hT) x).norm.const_mul M
  apply hMajor.mono' ((hf.stronglyMeasurable.smul
    (stronglyMeasurable_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu
      D basis T hT x)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro y
  change ‖f y • V T hT x y‖ ≤ M*‖p (σ*T) x y*f y‖
  have hV : ‖V T hT x y‖ ≤ M*p (σ*T) x y := by
    simpa only [ENNReal.ofReal_ofNat,lpNorm,Lp.norm_def] using (h T hT x y).2
  calc
    _ = |f y| * ‖V T hT x y‖ := by rw [norm_smul,Real.norm_eq_abs]
    _ ≤ |f y| * (M*p (σ*T) x y) := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
    _ = _ := by
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (heat.nonneg _ (mul_pos hσ hT) x y)]
      ring

include hdw hl hf hb in
/-- Dominated convergence interchanges the true original endpoint series and spatial integral. -/
theorem hasSum_integral (T : ℝ) (hT : 0 < T) (x : X) :
    HasSum (fun n ↦ ∫ y, f y • I n T hT x y ∂μ) (∫ y, f y • V T hT x y ∂μ) := by
  obtain ⟨A,E,_,_,h⟩ := FundamentalWhiteSeries.summable_norm μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis 2 one_le_two
  let M := A*Real.exp (E*T)
  let b : ℕ → X → ℝ := fun n y ↦ |f y| * ‖I n T hT x y‖
  have hN (y : X) : Summable (fun n ↦ ‖I n T hT x y‖) ∧
      (∑' n, ‖I n T hT x y‖) ≤ M*p (σ*T) x y := by
    simpa only [ENNReal.ofReal_ofNat,lpNorm,Lp.norm_def] using (h T hT x y).2
  have hS (y : X) : Summable (fun n ↦ b n y) := (hN y).1.mul_left |f y|
  have hBm (n : ℕ) : StronglyMeasurable (b n) :=
    hf.stronglyMeasurable.norm.mul
      (stronglyMeasurable_term μ p heat β r dw c C hc hC hr hr1 hu D basis n T hT x).norm
  have hBmSum : StronglyMeasurable (fun y ↦ ∑' n, b n y) := by
    apply stronglyMeasurable_of_tendsto
      (f := fun N y ↦ ∑ n ∈ Finset.range N, b n y) atTop
    · intro N
      exact Finset.stronglyMeasurable_fun_sum (Finset.range N) (fun n _ ↦ hBm n)
    · exact tendsto_pi_nhds.mpr (fun y ↦ (hS y).hasSum.tendsto_sum_nat)
  have hσ : 0 < σ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hMajor := (HeatInitialProfile.integrable μ p heat.mass f hb
    (σ*T) (mul_pos hσ hT) x).norm.const_mul M
  have hBi : Integrable (fun y ↦ ∑' n, b n y) μ := by
    apply hMajor.mono' hBmSum.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    rw [Real.norm_of_nonneg (tsum_nonneg (fun n ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)))]
    calc
      _ = |f y| * ∑' n, ‖I n T hT x y‖ := tsum_mul_left
      _ ≤ |f y| * (M*p (σ*T) x y) := mul_le_mul_of_nonneg_left (hN y).2 (abs_nonneg _)
      _ = _ := by
        simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (heat.nonneg _ (mul_pos hσ hT) x y)]
        ring
  apply hasSum_integral_of_dominated_convergence b
  · intro n
    exact (hf.stronglyMeasurable.smul
      (stronglyMeasurable_term μ p heat β r dw c C hc hC hr hr1 hu
        D basis n T hT x)).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall (fun y ↦ by
      simp only [norm_smul,Real.norm_eq_abs,b]
      exact le_rfl)
  · exact Filter.Eventually.of_forall hS
  · exact hBi
  · exact Filter.Eventually.of_forall (fun y ↦
      (FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
        T hT x y).const_smul (f y))
end BCCK.FundamentalSpatialSeries
