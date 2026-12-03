module
public import BCCK.FundamentalWhiteNorm

/-! # The dilated white comparator in the same source tensor space -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal TensorProduct
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalWhiteFixedCovarianceDilation

open PAM.OrderedWienerTensor

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))

local notation "q" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale q (c/2) C
local notation "B" => HeatProfileDilation.constant r q (c/2) c C
local notation "pp" => (fun t ↦ p (σ*t))
local notation "Cσ" => C*σ^(-r)
local notation "scalePositive" => HeatProfileDilation.scale_pos q (c/2) C (half_pos hc) hC
local notation "dilatedHeat" => FundamentalWhiteDecay.dilated_properties μ p heat σ scalePositive
local notation "plainUpper" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "G" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le plainUpper

omit [MetricSpace X] [MeasurableSpace X] [SigmaFinite μ] in
include hc hC in
theorem dilatedConstant_nonneg : 0 ≤ Cσ :=
  mul_nonneg hC.le (Real.rpow_nonneg (scalePositive).le _)

include hc hC hu in
omit [MeasurableSpace X] [SigmaFinite μ] in
theorem dilated_upper (t : ℝ) (ht : 0 < t) (x y : X) :
    pp t x y ≤ Cσ*t^(-r) := by
  have h := plainUpper (σ*t) (mul_pos scalePositive ht) x y
  rw [Real.mul_rpow (scalePositive).le ht.le,← mul_assoc] at h
  exact h

local notation "hU" => dilated_upper p r dw c C hc hC hu
local notation "hpos" => dilatedConstant_nonneg r dw c C hc hC

/-- The literal comparator changes each heat factor and uses the same original white space. -/
def dilated (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    SymmetricPower (WhiteNoiseSpace.Space μ) n :=
  FundamentalWhiteTensor.kernel μ pp β dilatedHeat r Cσ hr hr1 hpos hU n T hT x y

local notation "D" => dilated μ p heat β r dw c C hc hC hr hr1 hu

theorem dilated_coefficient (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    WhiteHeatTensor.equivalence μ n (D n T hT x y).val =ᵐ[WhiteHeatChainMeasure.tuple μ n]
      WhiteTensorAveraging.scalarAverage n (FundamentalKernel.ordered pp β T x y) :=
  FundamentalWhiteTensor.kernel_ae μ pp β dilatedHeat r Cσ hr hr1 hpos hU n T hT x y

include hdw hl in
theorem factorial_norm_le_dilated (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (n.factorial:ℝ)*‖(G n T hT x y).val‖^2 ≤
      (((C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q)))^2) *
        ((n.factorial:ℝ)*‖(D n T hT x y).val‖^2) := by
  have h := FundamentalWhiteDecay.energy_le_dilated μ p heat β r dw c C hdw hc hC hl hu n T hT x y
  have hfin : FundamentalWhiteEnergy.energy μ pp β n T x y < ⊤ :=
    (FundamentalWhiteEnergy.damped_energy μ pp β (dilatedHeat).measurable (dilatedHeat).symmetric
      (dilatedHeat).chapman r Cσ (fun t ht z ↦ hU t ht z z) hr hr1 hpos (dilatedHeat).nonneg hU
      1 zero_lt_one n T hT x y).trans_lt ENNReal.ofReal_lt_top
  have he := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne h
  rw [FundamentalWhiteTensor.factorial_norm_sq μ p β heat r C hr hr1 hC.le plainUpper,
    dilated,FundamentalWhiteTensor.factorial_norm_sq μ pp β dilatedHeat r Cσ hr hr1 hpos hU]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using he

end BCCK.FundamentalWhiteFixedCovarianceDilation
