module
public import BCCK.FundamentalColoredExactNorm
public import BCCK.FundamentalWhiteRealRecurrence
public import BCCK.FundamentalWeightedSupremum

/-! # The weighted fundamental recurrence for white and positive-order noise -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalWhiteExactRecurrence

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "M" => energySup μ p β
local notation "W" => FundamentalWeightedSupremum.weight

include heat hr hr1 hC hU in
theorem weightedSup_finite (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    FundamentalWeightedSupremum.weightedSup r ρ (M n) < ⊤ := by
  have hb := FundamentalWeightedSupremum.weightedSup_le_of_damped r ρ
    (C^2*(2*β^2*2^(2*r)*WhiteHeatChainEnergy.lagConstant r C ρ)^n) (M n)
    (by simpa only [neg_mul] using energySup_le_damped μ p β heat r C hr hr1 hC hU ρ hρ n)
  exact hb.trans_lt ENNReal.ofReal_lt_top

include heat hr hr1 hC hU in
theorem weighted_normSup_succ_le (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    (⨆ T : Ioi (0:ℝ), W r ρ T * (M (n+1) T).toReal) ≤
      (2*β^2*(C*2^(-r)))*2^(2*r)*((1/ρ)^(-r+1)*Real.Gamma (-r+1)) *
        (⨆ s : Ioi (0:ℝ), W r ρ s * (M n s).toReal) := by
  exact FundamentalWeightedSupremum.weighted_real_sup_le (-r) r ρ (2*β^2*(C*2^(-r)))
    (by linarith) hr hρ (by positivity) (M n) (M (n+1))
    (weightedSup_finite μ p β heat r C hr hr1 hC hU ρ hρ n)
    (weightedSup_finite μ p β heat r C hr hr1 hC hU ρ hρ (n+1))
    (fun T _ ↦ energySup_succ_le μ p β heat r C hr hr1 hC hU n T)

end BCCK.FundamentalWhiteExactRecurrence

namespace BCCK.FundamentalColoredExactNorm

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "M" => normSup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
local notation "W" => FundamentalWeightedSupremum.weight

theorem weightedSup_finite (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    FundamentalWeightedSupremum.weightedSup r ρ (M n) < ⊤ := by
  have hb := FundamentalWeightedSupremum.weightedSup_le_of_damped r ρ
    (C^2*(2*2^(2*r)*ColoredHeatChainEnergy.lagConstant γ r C ρ β)^n) (M n)
    (by simpa only [neg_mul] using (normSup_le_damped μ p β hp hn hmass hsym hCK
      γ r C hγ h2γr hC hD hu ρ hρ n))
  exact hb.trans_lt ENNReal.ofReal_lt_top

theorem weighted_normSup_succ_le (hβ : 0 ≤ β) (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    (⨆ T : Ioi (0:ℝ), W r ρ T * (M (n+1) T).toReal) ≤
      (2*β^2*HeatExponentialEnergy.coefficient γ r C)*2^(2*r)*
        ((1/ρ)^(2*γ-r+1)*Real.Gamma (2*γ-r+1)) *
        (⨆ s : Ioi (0:ℝ), W r ρ s * (M n s).toReal) := by
  exact FundamentalWeightedSupremum.weighted_real_sup_le (2*γ-r) r ρ
    (2*β^2*HeatExponentialEnergy.coefficient γ r C) (by linarith) (by linarith) hρ
    (mul_nonneg (by positivity) (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC))
    (M n) (M (n+1)) (weightedSup_finite μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu ρ hρ n)
    (weightedSup_finite μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu ρ hρ (n+1))
    (fun T ht ↦ normSup_succ_le μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T ht)

end BCCK.FundamentalColoredExactNorm
