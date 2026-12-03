module
public import BCCK.SourceWhiteMomentLower
public import BCCK.WhiteMildMean
public import BCCK.MomentRateConvexity

/-! # The original white common Lyapunov rate as a real-order family

The selected rate retains every source mild competitor on the original given
noise space. Its domain is p≥1; the value zero below that domain is only an
arbitrary extension. The first-order endpoint is exactly zero. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceWhiteRateFamily
variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
  (hl : ∀ t > 0, ∀ x y, cH * t ^ (-dh / dw) *
    Real.exp (-(CH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) *
    Real.exp (-(cH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B)
  (hcontinuous : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t ↦ B t ω))
  (hdh : 0 < dh) (hdw : 2 ≤ dw) (hrec : dh < dw) (β : ℝ) (hCμ : 0 < Cμ)
  {ν : Measure Ω} [ν.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω ν)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "k" => PositiveTimeHeat.zeroExtend p
local notation "trans" => SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
local notation "heat" => SourceWhiteMild.kernel_properties μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s trans
local notation "Σμ" => AhlforsMeasure.sigmaFinite o dh Cμ hupper
local notation "SC" => AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
set_option quotPrecheck false in
local notation "Sol" => fun u₀ ↦
  letI : SigmaFinite μ := Σμ
  letI : SecondCountableTopology X := SC
  WhiteMildCompetitor.Solution μ k (heat).measurable D basis u₀ β

/-- Actual initial- and point-independent source white rate, on its exact domain p≥1. -/
def rate (q : ℝ) : ℝ := if hq : 1 ≤ q then
  Classical.choose (SourceWhiteLyapunovRate.exists_rate μ o dh dw cμ Cμ hcμ hlower hupper p hp
    cH CH hcH hCH hl hu
    s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis q hq) else 0
local notation "Λ" => fun b q ↦ rate μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu
  s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q

/-- The family retains every original nonzero nonnegative bounded initial class
and every competitor. -/
theorem rate_spec (q : ℝ) (hq : 1 ≤ q) :
    0 ≤ Λ β q ∧ ∀ (u₀ : X → ℝ), Measurable u₀ → MemLp u₀ ⊤ μ →
      0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 → ∀ (v : Sol u₀) (x : X),
      Tendsto (fun t : ℝ ↦ Real.log (∫ ω, v.value ((t.toNNReal,x),ω)^q ∂ν)/t)
        atTop (𝓝 (Λ β q)) := by
  simp only [rate,dite_eq_left hq]
  exact Classical.choose_spec (SourceWhiteLyapunovRate.exists_rate
    μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu
    s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis q hq)

omit [BorelSpace X] in
include o hcμ hlower in
theorem measure_ne_zero : μ ≠ 0 := by
  intro hzero
  have h := hlower o 1 zero_lt_one
  simp only [hzero,zero_apply,Real.one_rpow,mul_one] at h
  exact (ENNReal.ofReal_pos.mpr hcμ).not_ge h

omit [BorelSpace X] in
include o hcμ hlower in
theorem one_not_ae_zero : ¬ (fun _ : X ↦ (1:ℝ)) =ᵐ[μ] 0 := by
  let : (ae μ).NeBot := ae_neBot.mpr (measure_ne_zero μ o dh cμ hcμ hlower)
  intro h
  obtain ⟨_,hx⟩ := h.exists
  exact _root_.one_ne_zero hx

/-- One actual source flat solution on the original given noise, for computing the common rate. -/
def flat : Sol (fun _ ↦ (1:ℝ)) :=
  SourceWhiteMild.solution μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu
    s trans hdh hdw hrec β (fun _ ↦ 1) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le))) D basis
local notation "F" => flat μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu
  s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis

/-- The original flat first moment is exactly one at every positive time. -/
theorem flat_mean (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, (F).value ((t.toNNReal,x),ω) ∂ν) = 1 := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  have h := WhiteMildMean.integral_value μ k (heat).measurable D basis
    (fun _ ↦ (1:ℝ)) β F t.toNNReal x
  rw [HeatInitialProfile.value,ite_eq_left (by simpa only [Real.coe_toNNReal t ht.le] using ht),
    HeatSpatialSmoothing.average,Real.coe_toNNReal t ht.le] at h
  simpa only [mul_one,(heat).mass t ht x] using h

/-- Exact first-order endpoint of the original common white rate family. -/
theorem rate_one : Λ β 1 = 0 := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  have h := (rate_spec μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B hB
    ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis 1 le_rfl).2
    (fun _ ↦ 1) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le)))
    (ae_of_all μ (fun _ ↦ zero_le_one)) (one_not_ae_zero μ o dh cμ hcμ hlower) F o
  have hzero : Tendsto (fun t : ℝ ↦ Real.log (∫ ω, (F).value ((t.toNNReal,o),ω)^(1:ℝ) ∂ν)/t)
      atTop (𝓝 (0:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Real.rpow_one,flat_mean μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
      hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis t ht o,Real.log_one,zero_div]
  exact tendsto_nhds_unique h hzero

/-- Every actual source flat field has finite moments at each real order p≥1. -/
theorem flat_memLp (q : ℝ) (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x : X) :
    MemLp (fun ω ↦ (F).value ((T,x),ω)) (ENNReal.ofReal q) ν := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  let : IsProbabilityMeasure ν := D.gaussian.isProbabilityMeasure
  let q' := max 2 q
  let ρ := (WhiteChaosHigherMoments.whiteConstant (dh/dw) CH*(q'-1)*β^2)^((1-dh/dw)⁻¹)+1
  have hρ : (WhiteChaosHigherMoments.whiteConstant (dh/dw) CH*(q'-1)*β^2)^((1-dh/dw)⁻¹)<ρ := by
    dsimp only [ρ]
    linarith
  have h := (SourceWhiteMild.lpNorm_le μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH
    hl hu s trans hdh hdw hrec β (fun _ ↦ 1) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le))) D basis
    F q' (le_max_left _ _) ρ hρ T hT x).1
  exact h.mono_exponent (ENNReal.ofReal_le_ofReal (le_max_right _ _))

include hadapt hcontinuous in
/-- Positivity of the original constructed flat field at every fixed positive parameter. -/
theorem flat_nonneg (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x : X) :
    0 ≤ᵐ[ν] fun ω ↦ (F).value ((T,x),ω) := by
  have h := SourceWhiteMildPositivity.ae_nonneg_and_pos μ o dh dw cμ Cμ hcμ hlower hupper
    p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hdh hdw hrec β
    (fun _ ↦ 1) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le)))
    (ae_of_all μ (fun _ ↦ zero_le_one)) D basis T hT x (hcontinuous x)
  exact h.1

/-- The selected flat solution computes the same actual rate at each point and each real p≥1. -/
theorem flat_has_rate (q : ℝ) (hq : 1 ≤ q) (x : X) :
    Tendsto (fun t : ℝ ↦ Real.log (∫ ω, (F).value ((t.toNNReal,x),ω)^q ∂ν)/t)
      atTop (𝓝 (Λ β q)) := by
  exact (rate_spec μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B hB
    ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis q hq).2
    (fun _ ↦ 1) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le)))
    (ae_of_all μ (fun _ ↦ zero_le_one)) (one_not_ae_zero μ o dh cμ hcμ hlower) F x
end BCCK.SourceWhiteRateFamily
