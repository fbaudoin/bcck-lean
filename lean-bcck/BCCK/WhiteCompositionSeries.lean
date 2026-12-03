module
public import BCCK.WhiteSplitCoefficientIntegral
public import BCCK.BilinearSectionSeries
public import BCCK.IndependentSectionProduct

/-! # White stochastic composition via the genuine original absolutely summable coefficient product -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory Finset
open scoped ENNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteCompositionSeries
open FundamentalWhiteJoint
open PAM.OrderedWienerTensor

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X)
local notation "A" => Ioo 0 a
local notation "B" => Ioo a (a+(T-a))
local notation "E" => WhiteSplitSupportedSeries.early μ p heat β r dw c C hc hC hr hr1 hu D basis a ha y
local notation "L" => WhiteSplitSupportedSeries.late μ p heat β r dw c C hc hC hr hr1 hu D basis a T ha haT x
local notation "EV" => WhiteSplitSupportedSeries.earlyValue μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha y
local notation "LV" => WhiteSplitSupportedSeries.lateValue μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x
local notation "hE" => WhiteSplitSupportedSeries.hasSum_early μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a ha y
local notation "hL" => WhiteSplitSupportedSeries.hasSum_late μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x
local notation "mE" => WhiteSplitSupportedSeries.stronglyMeasurable_early μ p heat β r dw c C hc hC hr hr1 hu D basis a ha y
local notation "mL" => WhiteSplitSupportedSeries.stronglyMeasurable_late μ p heat β r dw c C hc hC hr hr1 hu D basis a T ha haT x
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C
local notation "Cprod" => IndependentLpSubspaces.continuousBilinear P (D.supportedSigma A) (D.supportedSigma B)
  (WhiteSplitCoefficientIntegral.independent μ D a T)
local notation "val" => FundamentalWhiteSum.value μ p heat β r dw c C hc hC hr hr1 hu D basis T (ha.trans haT) x y

include hdw hl in
/-- The original early and later full L² classes form strongly measurable spatial curves. -/
theorem stronglyMeasurable_values : StronglyMeasurable EV ∧ StronglyMeasurable LV := by
  constructor
  · apply stronglyMeasurable_of_tendsto atTop (f := fun n z ↦ ∑ k ∈ range n, E k z)
    · intro n
      simpa only [Finset.sum_apply] using Finset.stronglyMeasurable_fun_sum (range n) (fun k _ ↦ mE k)
    · exact tendsto_pi_nhds.mpr (fun z ↦ (hE z).tendsto_sum_nat)
  · apply stronglyMeasurable_of_tendsto atTop (f := fun n z ↦ ∑ k ∈ range n, L k z)
    · intro n
      simpa only [Finset.sum_apply] using Finset.stronglyMeasurable_fun_sum (range n) (fun k _ ↦ mL k)
    · exact tendsto_pi_nhds.mpr (fun z ↦ (hL z).tendsto_sum_nat)

include hdw hl in
/-- The product of the two actual absolute coefficient sums is spatially integrable. -/
theorem absolute_estimate :
    (∀ z, Summable (fun n ↦ ‖E n z‖)) ∧ (∀ z, Summable (fun m ↦ ‖L m z‖)) ∧
      Integrable (fun z ↦ (∑' n, ‖E n z‖)*(∑' m, ‖L m z‖)) μ := by
  obtain ⟨M,hM,hEM⟩ := WhiteSplitSupportedSeries.early_bound μ p heat β r dw c C hdw hc hC
    hr hr1 hl hu D basis a ha y
  obtain ⟨R,hR,hLM⟩ := WhiteSplitSupportedSeries.late_bound μ p heat β r dw c C hdw hc hC
    hr hr1 hl hu D basis a T ha haT x
  have hσ := HeatProfileDilation.scale_pos (1/(dw-1)) (c/2) C (half_pos hc) hC
  have hA : Measurable (fun z ↦ ∑' n, ‖E n z‖) := Measurable.tsum (fun n ↦ (mE n).norm.measurable)
  have hB : Measurable (fun z ↦ ∑' n, ‖L n z‖) := Measurable.tsum (fun n ↦ (mL n).norm.measurable)
  refine ⟨fun z ↦ (hEM z).1,fun z ↦ (hLM z).1,?_⟩
  exact (HeatProductMajorant.integrable_mul μ p heat (σ*a) (σ*(T-a)) M R
    (mul_pos hσ ha) (mul_pos hσ (sub_pos.mpr haT)) hM x y _ _ hA.aestronglyMeasurable
    hB.aestronglyMeasurable (fun _ ↦ tsum_nonneg (fun _ ↦ norm_nonneg _))
    (fun _ ↦ tsum_nonneg (fun _ ↦ norm_nonneg _)) (fun z ↦ (hEM z).2) (fun z ↦ (hLM z).2)).1

include hdw hl in
/-- The actual full independent product belongs to the spatially integrable L² class. -/
theorem norm_values_integrable : Integrable (fun z ↦ ‖EV z‖ * ‖LV z‖) μ := by
  obtain ⟨ha₁,ha₂,hint⟩ := absolute_estimate μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x y
  obtain ⟨hm₁,hm₂⟩ := stronglyMeasurable_values μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x y
  apply hint.mono' (hm₁.norm.mul hm₂.norm).aestronglyMeasurable
  refine ae_of_all _ (fun z ↦ ?_)
  change ‖‖EV z‖ * ‖LV z‖‖ ≤ (∑' n, ‖E n z‖) * (∑' m, ‖L m z‖)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h₁ : ‖EV z‖ ≤ ∑' n, ‖E n z‖ := by
    rw [← (hE z).tsum_eq]
    exact norm_tsum_le_tsum_norm (ha₁ z)
  have h₂ : ‖LV z‖ ≤ ∑' n, ‖L n z‖ := by
    rw [← (hL z).tsum_eq]
    exact norm_tsum_le_tsum_norm (ha₂ z)
  exact mul_le_mul h₁ h₂ (norm_nonneg _) (tsum_nonneg (fun _ ↦ norm_nonneg _))

include hdw hl in
/-- Integrating the two complete independent series gives the full original zero-start class. -/
theorem value_eq_integral : val = ∫ z, Cprod (EV z) (LV z) ∂μ := by
  obtain ⟨ha₁,ha₂,hint⟩ := absolute_estimate μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x y
  have h := BilinearSectionSeries.hasSum_integral_antidiagonal μ Cprod E L EV LV hE hL ha₁ ha₂
    (fun n ↦ (mE n).aestronglyMeasurable) (fun m ↦ (mL m).aestronglyMeasurable) hint
  have hclass := FundamentalWhiteSum.hasSum_value μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    T (ha.trans haT) x y
  apply hclass.unique
  apply h.congr_fun
  intro N
  exact (WhiteSplitCoefficientIntegral.antidiagonal μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    a T ha haT x y N).symm
end BCCK.WhiteCompositionSeries
