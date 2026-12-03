module
public import BCCK.SourceWhiteIntermittency
public import BCCK.WhiteChaosMomentRate
/-! # The finite-order upper scaling of the original white Lyapunov family

The actual source moment upper rate controls the common finite rate. The final
structural constant precedes all positive couplings and real orders p≥2.
No sharp upper claim at orders 1<p<2 is made here. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceWhiteRateUpper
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

local notation "Λ" => fun b q ↦ SourceWhiteRateFamily.rate μ o dh dw cμ Cμ hcμ hlower hupper
  p hp cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis q
local notation "F" => SourceWhiteRateFamily.flat μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
  hcH hCH hl hu s P B hB ℱ hlaw hsmp hdh hdw hrec β D basis

/-- The original white critical damping controls the actual finite real-order rate. -/
theorem upper_critical (hβ : 0 < β) (q : ℝ) (hq : 2 ≤ q) :
    Λ β q ≤ q/2*(WhiteChaosHigherMoments.whiteConstant (dh/dw) CH*(q-1)*β^2)^((1-dh/dw)⁻¹) := by
  let : SigmaFinite μ := Σμ
  let : SecondCountableTopology X := SC
  let m (T : ℝ≥0) := ∫ ω, |(F).value ((T,o),ω)|^q ∂ν
  have hNonneg (T : ℝ≥0) : 0 ≤ m T := integral_nonneg
    (fun ω ↦ Real.rpow_nonneg (abs_nonneg _) q)
  have hr := SourceWhiteRateFamily.flat_has_rate μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
    hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis q
    (one_le_two.trans hq) o
  have hrAbs : Tendsto (fun t : ℝ ↦ Real.log (m t.toNNReal)/t) atTop (𝓝 (Λ β q)) := by
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hn := SourceWhiteRateFamily.flat_nonneg μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
      hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β D basis
      t.toNNReal (by simpa only [Real.coe_toNNReal t ht.le] using ht) o
    apply congrArg (fun z : ℝ ↦ Real.log z/t)
    apply integral_congr_ae
    filter_upwards [hn] with ω hω
    rw [abs_of_nonneg hω]
  have hrNN : Tendsto (fun T : ℝ≥0 ↦ Real.log (m T)/(T:ℝ)) atTop (𝓝 (Λ β q)) := by
    have hh := hrAbs.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    change Tendsto (fun T : ℝ≥0 ↦ Real.log (m (T:ℝ).toNNReal)/(T:ℝ)) atTop (𝓝 (Λ β q)) at hh
    simpa only [Real.toNNReal_coe] using hh
  have hRatePos := SourceWhiteIntermittency.rate_pos μ o dh dw cμ Cμ hcμ hlower hupper p hp
    cH CH hcH hCH hl hu s P B hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec β hCμ D basis
    hβ q (lt_of_lt_of_le one_lt_two hq)
  have hpositive : ∀ᶠ T in atTop, 0 < m T := by
    filter_upwards [hrNN.eventually (eventually_gt_nhds hRatePos)] with T hT
    by_contra! hn
    have hz := le_antisymm hn (hNonneg T)
    rw [hz,Real.log_zero,zero_div] at hT
    exact (lt_irrefl 0) hT
  have hExp : PAM.FiniteMomentExponent.HasExponent m (Λ β q) := ⟨hpositive,hrNN⟩
  have hUpper := SourceWhiteMild.upperRate_le μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH
    hcH hCH hl hu s trans hdh hdw hrec β (fun _ ↦ (1:ℝ)) measurable_const
    (memLp_top_of_bound aestronglyMeasurable_const 1 (ae_of_all μ (fun _ ↦ norm_one.le)))
    D basis F q hq o
  change PAM.MomentUpperRate.upperRate (fun T ↦ ENNReal.ofReal (m T)) ≤ _ at hUpper
  rw [PAM.MomentUpperRate.upperRate_of_hasExponent hExp] at hUpper
  have hReal : Λ β q ≤
      q*(WhiteChaosHigherMoments.whiteConstant (dh/dw) CH*(q-1)*β^2)^((1-dh/dw)⁻¹)/2 :=
    EReal.coe_le_coe_iff.mp hUpper
  convert hReal using 1
  ring

omit β in
/-- One exact structural upper constant is independent of coupling and finite order p≥2. -/
theorem upper_scaling : ∃ K : ℝ, 0 < K ∧ ∀ b > 0, ∀ q ≥ 2,
    Λ b q ≤ K*q*(b^2*(q-1))^(dw/(dw-dh)) := by
  let W := WhiteChaosHigherMoments.whiteConstant (dh/dw) CH
  have hdw0 : 0 < dw := lt_of_lt_of_le zero_lt_two hdw
  have hr : dh/dw < 1 := (div_lt_one hdw0).mpr hrec
  have hW : 0 < W := mul_pos (mul_pos hCH (Real.rpow_pos_of_pos two_pos _))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hr))
  refine ⟨W^(dw/(dw-dh))/2,div_pos (Real.rpow_pos_of_pos hW _) two_pos,?_⟩
  intro b hb q hq
  have h := upper_critical μ o dh dw cμ Cμ hcμ hlower hupper p hp cH CH hcH hCH hl hu s P B
    hB ℱ hadapt hlaw hsmp hcontinuous hdh hdw hrec b hCμ D basis hb q hq
  rw [SourceWhiteMild.critical_exponent_eq dh dw hdw] at h
  have he : WhiteChaosHigherMoments.whiteConstant (dh/dw) CH*(q-1)*b^2 = W*(b^2*(q-1)) := by
    dsimp only [W]
    ring
  rw [he,Real.mul_rpow hW.le (mul_nonneg (sq_nonneg _) (by linarith))] at h
  convert h using 1
  ring
end BCCK.SourceWhiteRateUpper
