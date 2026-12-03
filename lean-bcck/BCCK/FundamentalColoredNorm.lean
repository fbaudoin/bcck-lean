module
public import BCCK.FundamentalColoredDecay
public import BCCK.FundamentalColoredTensor
public import BCCK.FundamentalWhiteNorm

/-! # The all-degree original colored endpoint Wiener variances -/

@[expose] public section
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredNorm

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "wexp" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale wexp (c/2) C
local notation "B" => HeatProfileDilation.constant r wexp (c/2) c C
local notation "Cσ" => C*σ^(-r)
local notation "pp" => (fun t ↦ p (σ*t))

local notation "S" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "L" => ColoredHeatChainEnergy.lagConstant γ r Cσ

include hdw hl in
theorem factorial_norm_sq_le (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (n.factorial : ℝ)*‖K n T hT x y‖^2 ≤
      (Cσ*(C*B)*T^(-r)*Real.exp (-(c/2*(dist x y^dw/T)^wexp)))^2 *
        ((C*B)^2*(σ^γ)^2*(2*2^(2*r)*L ρ β))^n * Real.exp (ρ*T) := by
  have hσ : 0 < σ := HeatProfileDilation.scale_pos wexp (c/2) C (half_pos hc) hC
  have hB : 0 < B := HeatProfileDilation.constant_pos r wexp (c/2) c C (half_pos hc) hc hC
  have hCσ : 0 ≤ Cσ := mul_nonneg hC.le (Real.rpow_nonneg hσ.le _)
  have hU' (t : ℝ) (ht : 0 < t) (x y : X) : (pp) t x y ≤ Cσ*t^(-r) := by
    have h := hU (σ*t) (mul_pos hσ ht) x y
    rw [Real.mul_rpow hσ.le ht.le,← mul_assoc] at h
    exact h
  let hk := FundamentalWhiteDecay.dilated_properties μ p heat σ hσ
  have h := FundamentalColoredEnergy.damped_energy μ pp β hk.measurable hk.nonneg hk.mass
    hk.symmetric hk.chapman γ r Cσ hγ h2γr hCσ hD hU' ρ hρ n T hT x y
  have he := (FundamentalColoredDecay.energy_le_dilated μ p heat β r dw c C hdw hc hC hl hu γ n T hT x y).trans
    (mul_le_mul' le_rfl h)
  have hf := FundamentalColoredTensor.factorial_norm_le μ p β heat.measurable heat.nonneg
    heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU n T hT x y
  have hL : 0 ≤ L ρ β :=
    ColoredHeatChainEnergy.lagConstant_nonneg r Cσ γ hγ h2γr hCσ β ρ hρ hD
  have hσγ : 0 ≤ σ^γ := Real.rpow_nonneg hσ.le _
  simp only [← ENNReal.ofReal_pow hσγ, ← ENNReal.ofReal_mul (pow_nonneg hσγ _),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg hσγ _) (pow_nonneg hσγ _)))] at he
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine (hf.trans he).trans_eq ?_
  congr 1
  have hpow : T^(-2*r) = (T^(-r))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]
    congr 1
    norm_num
    ring
  rw [hpow]
  simp only [mul_pow,pow_succ]
  ring

end BCCK.FundamentalColoredNorm
