module
public import BCCK.SourceColoredPicardMeasurability
public import BCCK.SourceStructuralWeakBakryEmery
public import BCCK.ColoredPicardRealRecurrence

/-! # The colored running moment from the original diffusion and heat assumptions -/

@[expose] public section
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3500000

namespace BCCK.SourcePicardMeasurableFromStanding

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (dh dw cV CV : ℝ) (hdh : 0 < dh) (hdw : 2 ≤ dw)
  (hcV : 0 < cV) (hCV : 0 < CV)
  (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
  (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (sdata : SourceHeatKernelProperties.SemigroupData μ p) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y, c*t^(-dh/dw)*
    Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-dh/dw)*
    Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {A : Type*} [mA : MeasurableSpace A] (law : X → Measure A)
  [∀ x, IsProbabilityMeasure (law x)] (ℱ : Filtration ℝ≥0 mA) (B : ℝ≥0 → A → X)
  (hB : Measurable (Function.uncurry B)) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional law ℱ B)
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (law x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (hpath : ∀ x, ∀ᵐ a ∂law x, Continuous (fun t : ℝ≥0 ↦ B t a))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < dh/dw) (hD : 0 < 1+2*γ-dh/dw)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

local notation "r" => dh/dw
local notation "q" => 1/(dw-1)
local notation "ub" => SourceHeatAbsoluteTimeDifference.uniform_upper p r dw q c C hc hC
  (by simpa only [neg_div] using hupper)
local notation "H" => RieszSobolev.Sobolev μ γ p heat.measurable

include hdh hdw hcV hCV hvolL hp sdata hB hadapt hsmp hlaw hpath hlower in
/-- The original standing diffusion and geometric conditions imply measurability
of the exact real supremum. The weak Bakry–Émery bound is derived internally. -/
theorem colored :
    letI : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
    ∀ (D : IsonormalData.Data H Ω P) (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (n : ℕ),
      Measurable (fun t : ℝ ↦ if ht : 0 < t then SourcePicardMomentSupremum.moment
        (fun x : X ↦ HilbertWienerTransport.integral D basis n
          (ColoredSourceChaosSum.kernels μ p heat r C ub γ hγ hγr (le_of_lt hC)
            hD u₀ h₀ hb β t ht x n)) else 0) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hvolL hvolU
  let : Nonempty X := ⟨o⟩
  intro D basis n
  have hdw0 := zero_lt_two.trans_le hdw
  have hq : 0 < 1/(dw-1) := one_div_pos.mpr (sub_pos.mpr (one_lt_two.trans_le hdw))
  obtain ⟨κ,W,hκ,_,hW,hw⟩ := SourceStructuralWeakBakryEmery.estimate μ o dh dw cV CV
    hcV hCV hvolL hvolU p hp c C hc hC hlower hupper sdata law ℱ B hB hadapt hsmp hlaw hpath hdh hdw
  exact SourceColoredPicardMeasurability.measurable_moment μ p heat sdata dh dw q c C
    hdh hdw0 hq hc hC (by simpa only [neg_div] using hlower) (by simpa only [neg_div] using hupper)
    γ hγ hγr hD κ W hκ hW hw u₀ h₀ hb β D basis n

local notation "M" => ColoredPicardRealRecurrence.momentAt μ p heat r C ub γ hγ hγr
  (le_of_lt hC) hD u₀ h₀ hb β

include hdh hdw hcV hCV hvolL hp sdata hB hadapt hsmp hlaw hpath hlower in
/-- The literal original positive-color Picard supremum satisfies the ordinary
real Volterra inequality at every positive duration from the standing assumptions. -/
theorem recurrence :
    letI : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
    ∀ (D : IsonormalData.Data H Ω P) (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
      (n : ℕ) (T : ℝ), 0 < T →
      M D basis (n+1) T ≤
        HeatExponentialEnergy.coefficient γ r C * β^2 *
          (∫ s in Ioo (0:ℝ) T, (T-s)^(2*γ-r) * M D basis n s) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hvolL hvolU
  let : Nonempty X := ⟨o⟩
  intro D basis n T hT
  have hMeas : Measurable (M D basis n) := colored μ o dh dw cV CV hdh hdw hcV hCV hvolL hvolU
    p heat hp sdata c C hc hC hlower hupper law ℱ B hB hadapt hsmp hlaw hpath
    γ hγ hγr hD u₀ h₀ hb β D basis n
  have h := ColoredPicardRealRecurrence.moment_succ_le μ p heat r C ub γ hγ hγr
    (le_of_lt hC) hD u₀ h₀ hb β D basis n T.toNNReal (Real.toNNReal_pos.mpr hT) hMeas
  simpa only [Real.coe_toNNReal T hT.le] using h

end BCCK.SourcePicardMeasurableFromStanding
