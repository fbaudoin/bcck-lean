module
public import BCCK.FundamentalColoredExactNorm
public import BCCK.FundamentalColoredDecay
public import BCCK.PositiveMixedCovariance

/-! # The dilated heat-chain coefficient in the original colored covariance Hilbert space -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalColoredFixedCovarianceDilation

open PAM.OrderedWienerTensor

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)

local notation "q" => (1/(dw-1))
local notation "σ" => HeatProfileDilation.scale q (c/2) C
local notation "B" => HeatProfileDilation.constant r q (c/2) c C
local notation "pp" => (fun t ↦ p (σ*t))
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "H" => TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "plainUpper" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable
  heat.nonneg heat.mass r C plainUpper heat.symmetric heat.chapman γ hγ h2γr
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "G" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD plainUpper

local notation "scalePositive" => HeatProfileDilation.scale_pos q (c/2) C (half_pos hc) hC

include heat hc hC in
omit [SigmaFinite μ] [MetricSpace X] in
theorem energy_fixed_covariance (n : ℕ) (T : ℝ) (x y : X) :
    FundamentalColoredHalf.energy μ pp β (K := RK) n T x y =
    ((ENNReal.ofReal (σ^γ))^n*(ENNReal.ofReal (σ^γ))^n) *
      FundamentalColoredHalf.energy μ pp β (K := RieszKernel.kernel γ pp) n T x y := by
  conv_lhs => rw [FundamentalColoredDecay.kernel_eq_reverse_dilation μ p heat σ (scalePositive) γ,
    CovarianceFactorScale.endpoint_energy μ _ _ ENNReal.ofReal_ne_top]

include hu hγ h2γr hD in
/-- Only the heat factors of the literal test are dilated. Its covariance is the original one. -/
def dilatedOrdered (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    CovarianceTemporalTests.TestSpace μ hRK n := by
  have hσ : 0 < σ := scalePositive
  let k := FundamentalWhiteDecay.dilated_properties μ p heat σ hσ
  have hU (t : ℝ) (ht : 0 < t) (x y : X) : pp t x y ≤ (C*σ^(-r))*t^(-r) := by
    have hb := plainUpper (σ*t) (mul_pos hσ ht) x y
    rw [Real.mul_rpow hσ.le ht.le, ← mul_assoc] at hb
    exact hb
  have hC' : 0 ≤ C*σ^(-r) := mul_nonneg hC.le (Real.rpow_nonneg hσ.le _)
  refine ⟨FundamentalColoredTensor.raw pp β n T x y,
    FundamentalColoredTensor.measurable_raw pp β k.measurable n T x y,?_⟩
  change FundamentalColoredHalf.energy μ pp β (K := RK) n T x y < ⊤
  rw [energy_fixed_covariance μ p heat β dw c C hc hC γ]
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) ?_
  exact (FundamentalColoredEnergy.damped_energy μ pp β k.measurable k.nonneg k.mass
    k.symmetric k.chapman γ r (C*σ^(-r)) hγ h2γr hC' hD hU 1 zero_lt_one
    n T hT x y).trans_lt ENNReal.ofReal_lt_top

local notation "D" => dilatedOrdered μ p heat β r dw c C hc hC hu γ hγ h2γr hD

/-- The comparator is an actual symmetric power of the original temporal noise space. -/
def dilated (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) : SymmetricPower H n :=
  ⟨average H n (Vect n (D n T hT x y)),average_mem H _⟩

local notation "Dg" => dilated μ p heat β r dw c C hc hC hu γ hγ h2γr hD

theorem factorial_norm_dilated (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ENNReal.ofReal ((n.factorial:ℝ)*‖Dg n T hT x y‖^2) =
      FundamentalColoredHalf.energy μ pp β (K := RK) n T x y := by
  let f := D n T hT x y
  let F := CovarianceTemporalTests.averageTest μ hRK n f
  have hF : (F : (Fin n → ℝ) × (Fin n → X) → ℝ) = FiniteJointCovariance.scalarAverage n f := by
    funext z
    exact CovarianceTemporalTests.averageTest_apply μ hRK n f z.1 z.2
  let k := FundamentalWhiteDecay.dilated_properties μ p heat σ (scalePositive)
  have hn (z : (Fin n → ℝ) × (Fin n → X)) : 0 ≤ F.val z := by
    rw [hF]
    exact FundamentalColoredExactNorm.scalarAverage_nonneg pp β k.nonneg hβ n T hT x y z
  have hs (w : SymmetricPower H n) : ‖w‖^2 = inner ℝ w.val w.val :=
    (real_inner_self_eq_norm_sq w.val).symm
  rw [hs]
  have he' : (Dg n T hT x y).val = Vect n F :=
    (CovarianceTemporalTests.vector_averageTest μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n f).symm
  rw [he']
  let e := CovarianceTemporalTensor.equivalence μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
  rw [← e.inner_map_map]
  change ENNReal.ofReal ((n.factorial:ℝ)*inner ℝ (e (Vect n F)) (e (Vect n F))) = _
  have he : e (Vect n F) = AdmissibleJointFields.fieldOfEnergy (TM n) (PX n)
      (FiniteFactorKernel.measurable_kernel hRK n) F F.property.1 F.property.2 :=
    CovarianceTemporalTensor.equivalence_ofEnergy μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
      n F F.property.1 F.property.2
  rw [he,PositiveMixedCovariance.inner_fieldOfEnergy _ _ _ F.property.1 F.property.1
    F.property.2 F.property.2 hn hn, PositiveMixedCovariance.self_eq_energy _ _ (FiniteFactorKernel.measurable_kernel hRK n) F.property.1]
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [ENNReal.ofReal_mul hf.le,ENNReal.ofReal_toReal F.property.2.ne,hF,
    FiniteJointCovariance.scalarAverage_energy μ hRK n f.property
      (ColoredHeatChainSupport.slot_unique pp (fun t z ↦ pp t z y) β n T x),← mul_assoc,
    ← ENNReal.ofReal_mul hf.le,mul_inv_cancel₀ hf.ne',ENNReal.ofReal_one,one_mul]
  rfl

include hdw hl in
/-- The source off-diagonal comparison keeps both tensors in the same original space. -/
theorem factorial_norm_le_dilated (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (n.factorial:ℝ)*‖G n T hT x y‖^2 ≤
      (((C*B)^(n+1)*Real.exp (-(c/2*(dist x y^dw/T)^q)))^2) *
        ((n.factorial:ℝ)*‖Dg n T hT x y‖^2) := by
  have h := FundamentalColoredDecay.energy_le_dilated μ p heat β r dw c C hdw hc hC hl hu γ n T hT x y
  rw [mul_assoc,← energy_fixed_covariance μ p heat β dw c C hc hC γ,
    ← factorial_norm_dilated μ p heat β r dw c C hc hC hu γ hγ h2γr hD hβ n T hT x y,
    ← FundamentalColoredExactNorm.factorial_norm_eq μ p β heat.measurable heat.nonneg
      heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD plainUpper hβ n T hT x y,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end BCCK.FundamentalColoredFixedCovarianceDilation
