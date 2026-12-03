module
public import BCCK.FundamentalWhiteTensor
public import BCCK.FundamentalWhiteDecay
public import BCCK.GeometricChaosLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The all-degree white fundamental variance with the literal endpoint profile -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalWhiteNorm

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "wexp" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale wexp (c/2) C
local notation "B" => HeatProfileDilation.constant r wexp (c/2) c C
local notation "Cσ" => C*σ^(-r)
local notation "pp" => (fun t ↦ p (σ*t))

omit [MeasurableSpace X] [SigmaFinite μ] in
include hc hC hu in
/-- The exact dimensional uniform original heat bound. -/
theorem uniform_upper (t : ℝ) (ht : 0 < t) (x y : X) :
    p t x y ≤ C*t^(-r) :=
  (hu t ht x y).trans (by
    have he : Real.exp (-(c*(dist x y^dw/t)^wexp)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le
        (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _)))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he
      (mul_nonneg hC.le (Real.rpow_nonneg ht.le _)))

local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le
  (uniform_upper p r dw c C hc hC hu)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- The actual homogeneous integral is on the original white noise space and probability law. -/
def term (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) : Lp ℝ 2 P :=
  HilbertWienerTransport.integral D basis n (K n t ht x y)

include hdw hl in
/-- The damped variance has the exact shape of a geometric chaos bound with endpoint decay. -/
theorem norm_sq_le (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ‖term μ p heat β r dw c C hc hC hr hr1 hu D basis n T hT x y‖^2 ≤
      (Cσ*(C*B)*T^(-r)*Real.exp (-(c/2*(dist x y^dw/T)^wexp)))^2 *
        ((C*B)^2*(2*β^2*2^(2*r)*WhiteHeatChainEnergy.lagConstant r Cσ ρ))^n * Real.exp (ρ*T) := by
  have hw : 0 < wexp := one_div_pos.mpr (sub_pos.mpr hdw)
  have hσ : 0 < σ := HeatProfileDilation.scale_pos wexp (c/2) C (half_pos hc) hC
  have hB : 0 < B := HeatProfileDilation.constant_pos r wexp (c/2) c C (half_pos hc) hc hC
  have hCσ : 0 ≤ Cσ := mul_nonneg hC.le (Real.rpow_nonneg hσ.le _)
  have hU (t : ℝ) (ht : 0 < t) (x y : X) : (pp) t x y ≤ Cσ*t^(-r) := by
    have h := uniform_upper p r dw c C hc hC hu (σ*t) (mul_pos hσ ht) x y
    rw [Real.mul_rpow hσ.le ht.le,← mul_assoc] at h
    exact h
  let hk := FundamentalWhiteDecay.dilated_properties μ p heat σ hσ
  have h := FundamentalWhiteEnergy.damped_energy μ pp β hk.measurable hk.symmetric hk.chapman
    r Cσ (fun t ht x ↦ hU t ht x x) hr hr1 hCσ hk.nonneg hU ρ hρ n T hT x y
  have he := (FundamentalWhiteDecay.energy_le_dilated μ p heat β r dw c C hdw hc hC hl hu n T hT x y).trans
    (mul_le_mul' le_rfl h)
  rw [term,HilbertWienerTransport.norm_integral_sq]
  change (n.factorial : ℝ)*‖(K n T hT x y).val‖^2 ≤ _
  rw [FundamentalWhiteTensor.factorial_norm_sq]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at he
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hL := WhiteHeatChainEnergy.lagConstant_nonneg r Cσ ρ hr1 hCσ hρ
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  refine hle.trans_eq ?_
  have hpow : T^(-2*r) = (T^(-r))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]
    congr 1
    norm_num
    ring
  rw [hpow]
  simp only [mul_pow,pow_succ]
  ring

end BCCK.FundamentalWhiteNorm
