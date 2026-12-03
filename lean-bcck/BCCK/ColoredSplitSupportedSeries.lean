module
public import BCCK.ColoredSupportedEndpointTerms
public import BCCK.FundamentalColoredJoint
public import BCCK.HeatProductMajorant

/-! # Measurable original colored split curves and their absolutely summable supported series -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSplitSupportedSeries
open FundamentalWhiteJoint

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data
    (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X)
local notation "A" => Ioo 0 a
local notation "B" => Ioo a (a+(T-a))
local notation "F" => lpMeas ℝ ℝ (D.supportedSigma A) 2 P
local notation "G" => lpMeas ℝ ℝ (D.supportedSigma B) 2 P
local notation "J" => TemporalExtension.shift (H := RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "Dlate" => IsonormalTimeTransport.data D (J a ha.le)
local notation "I" => fun d ↦ FundamentalColoredWiener.term μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu d basis
local notation "Val" => fun d ↦ FundamentalColoredSum.value μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu d basis
local notation "ht" => sub_pos.mpr haT
local notation "σ" => HeatProfileDilation.scale (1/(dw-1)) (c/2) C

/-- Genuine original earlier coefficient as an L² class of the original early sigma algebra. -/
def early (n : ℕ) (z : X) : F :=
  ⟨I D n a ha z y,ColoredSupportedEndpointTerms.initial_mem μ p heat β r dw c C
    hc hC γ hγ h2γr hD hu D basis n a ha z y⟩

/-- Genuine original later coefficient as an L² class of the original late sigma algebra. -/
def late (m : ℕ) (z : X) : G :=
  ⟨I Dlate m (T-a) ht x z,ColoredSupportedEndpointTerms.shifted_mem μ p heat β r dw c C
    hc hC γ hγ h2γr hD hu D basis
    a ha.le m (T-a) ht x z⟩

/-- Complete earlier endpoint series in the actual early L² subspace. -/
def earlyValue (z : X) : F :=
  ⟨Val D a ha z y,ColoredSupportedEndpointTerms.value_initial_mem μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a ha z y⟩

/-- Complete later endpoint series in the true late L² subspace. -/
def lateValue (z : X) : G :=
  ⟨Val Dlate (T-a) ht x z, ColoredSupportedEndpointTerms.value_shifted_mem μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis a ha.le (T-a) ht x z⟩

local notation "E" => early μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis a ha y
local notation "L" => late μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis a T ha haT x
local notation "EV" => earlyValue μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis a ha y
local notation "LV" => lateValue μ p heat β r dw c C hdw hc hC
  γ hγ h2γr hD hl hu D basis a T ha haT x

/-- Each early coefficient is strongly measurable in the original intermediate location. -/
theorem stronglyMeasurable_early (n : ℕ) : StronglyMeasurable (E n) := by
  let loc : X → Parameter X := fun z ↦ ⟨(a,(z,y)),ha⟩
  have hm : Measurable loc := by dsimp only [loc]; fun_prop
  have hs := (FundamentalColoredJoint.stronglyMeasurable_term μ p heat β r dw c C
    hc hC γ hγ h2γr hD hu D basis n).comp_measurable hm
  have h := SupportedLpSeries.stronglyMeasurable_lift P (D.supportedSigma A)
    (fun z : X ↦ I D n a ha z y) hs (fun z ↦ (E n z).property)
  exact h

/-- Each late coefficient is strongly measurable in the original intermediate location. -/
theorem stronglyMeasurable_late (m : ℕ) : StronglyMeasurable (L m) := by
  let loc : X → Parameter X := fun z ↦ ⟨(T-a,(x,z)),ht⟩
  have hm : Measurable loc := by dsimp only [loc]; fun_prop
  have hs := (FundamentalColoredJoint.stronglyMeasurable_term μ p heat β r dw c C
    hc hC γ hγ h2γr hD hu Dlate basis m).comp_measurable hm
  have h := SupportedLpSeries.stronglyMeasurable_lift P (D.supportedSigma B)
    (fun z : X ↦ I Dlate m (T-a) ht x z) hs (fun z ↦ (L m z).property)
  exact h

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Convergence holds in the same actual early sigma subspace. -/
theorem hasSum_early (z : X) : HasSum (fun n ↦ E n z) (EV z) := by
  apply SupportedLpSeries.hasSum_lift P (D.supportedSigma A)
  exact FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a ha z y

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Convergence holds in the same actual late sigma subspace. -/
theorem hasSum_late (z : X) : HasSum (fun m ↦ L m z) (LV z) := by
  apply SupportedLpSeries.hasSum_lift P (D.supportedSigma B)
  exact FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu Dlate basis (T-a) ht x z

include hdw hl in
omit [BorelSpace X] [SecondCountableTopology X] in
/-- The true early coefficient norm series has its original dilated heat profile majorant. -/
theorem early_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z,
    (Summable (fun n ↦ ‖E n z‖)) ∧ (∑' n, ‖E n z‖) ≤ M * p (σ*a) z y := by
  obtain ⟨M,R,hM,_,hb⟩ := FundamentalColoredSeries.summable_norm μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu D basis 2 one_le_two
  refine ⟨M*Real.exp (R*a),mul_nonneg hM.le (Real.exp_pos _).le,?_⟩
  intro z
  change Summable (fun n ↦ ‖I D n a ha z y‖) ∧ (∑' n, ‖I D n a ha z y‖) ≤ _
  simpa only [ENNReal.ofReal_ofNat,lpNorm,← Lp.norm_def] using (hb a ha z y).2

include hdw hl in
omit [BorelSpace X] [SecondCountableTopology X] in
/-- The true late coefficient norm series has its original dilated heat profile majorant. -/
theorem late_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z,
    (Summable (fun m ↦ ‖L m z‖)) ∧ (∑' m, ‖L m z‖) ≤ M * p (σ*(T-a)) x z := by
  obtain ⟨M,R,hM,_,hb⟩ := FundamentalColoredSeries.summable_norm μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu Dlate basis 2 one_le_two
  refine ⟨M*Real.exp (R*(T-a)),mul_nonneg hM.le (Real.exp_pos _).le,?_⟩
  intro z
  change Summable (fun n ↦ ‖I Dlate n (T-a) ht x z‖) ∧ (∑' n, ‖I Dlate n (T-a) ht x z‖) ≤ _
  simpa only [ENNReal.ofReal_ofNat,lpNorm,← Lp.norm_def] using (hb (T-a) ht x z).2
end BCCK.ColoredSplitSupportedSeries
