module

public import BCCK.GivenWhiteScalarIntegral
public import BCCK.TimeWeightedWhiteHeatEnergy
public import BCCK.JointCovarianceNormBound

/-! # Actual original-noise random white heat convolution -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace BCCK.GivenRandomWhiteHeatConvolution
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
  (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
    (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤
      ENNReal.ofReal (B * Real.exp (ρ * s)))
local notation "ν" => GivenWhiteScalarIntegral.timeMeasure T
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U

include hp hU in
/-- Original joint scalar measurability is preserved by the literal heat coefficient. -/
theorem measurable_scalar : Measurable Φ :=
  RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p hp T x) hU

/-- Original local time is genuinely a submeasure of positive Lebesgue time. -/
theorem local_le : ν ≤ TemporalNoise.timeMeasure :=
  Measure.restrict_mono Ioc_subset_Ioi_self le_rfl

include hp hU D hsym hCK hu hr hC hT hρ hB hsecond in
omit [P.IsComplete] in
/-- Before-terminal exponential moments derive the actual local scalar product L² class. -/
theorem membership : MemLp Φ 2 (((ν).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (TimeWeightedWhiteHeatEnergy.memLp_exponential P μ p hp hsym hCK r C hu hr hC T hT x
    U hU ρ B hρ hB hsecond).mono_measure
    (Measure.prod_mono (Measure.prod_mono (local_le T) le_rfl) le_rfl)

variable (ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
  AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s, ω), y)) P)

include ha in
omit [SigmaFinite μ] in
/-- Actual original scalar adaptation follows without a Hilbert predictability premise. -/
theorem adapted_scalar : ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ ((s, ω), y)) P := by
  filter_upwards [ha] with s hs
  filter_upwards [hs] with y hy
  exact hy.const_mul (AdditiveHeatConvolution.kernel p T x (s, y))

local notation "hm" => membership μ p hp hsym hCK r C hu hr hC D T hT x U hU ρ B hρ hB hsecond

/-- Genuine fixed-terminal random white Itô integral on the unchanged original Ω/P. -/
def process : ℝ≥0 → Ω → ℝ := GivenWhiteScalarIntegral.process μ D basis T Φ hm
  (measurable_scalar p hp T x U hU) (adapted_scalar μ p D T x U ha)

/-- Every selected path of the fixed-terminal process is continuous. -/
theorem continuous_process (ω : Ω) :
    Continuous (fun t ↦ process μ p hp hsym hCK r C hu hr hC D basis T hT x
      U hU ρ B hρ hB hsecond ha t ω) :=
  GivenWhiteScalarIntegral.continuous_process μ D basis T Φ hm
    (measurable_scalar p hp T x U hU) (adapted_scalar μ p D T x U ha) ω

/-- The actual fixed-terminal white integral is a martingale in its original all-test past. -/
theorem martingale_process :
    Martingale (process μ p hp hsym hCK r C hu hr hC D basis T hT x
      U hU ρ B hρ hB hsecond ha) D.filtration P :=
  GivenWhiteScalarIntegral.martingale_process μ D basis T Φ hm
    (measurable_scalar p hp T x U hU) (adapted_scalar μ p D T x U ha)

/-- The actual original terminal random white convolution. -/
def value : Ω → ℝ := process μ p hp hsym hCK r C hu hr hC D basis T hT x
  U hU ρ B hρ hB hsecond ha T

/-- The actual terminal white value uses only its original completed natural past. -/
theorem measurable_value : Measurable[D.filtration T]
    (value μ p hp hsym hCK r C hu hr hC D basis T hT x U hU ρ B hρ hB hsecond ha) :=
  ((martingale_process μ p hp hsym hCK r C hu hr hC D basis T hT x
    U hU ρ B hρ hB hsecond ha).1 T).measurable

/-- Literal original white square energy, with no pointwise covariance kernel. -/
theorem value_energy :
    (∫ ω, value μ p hp hsym hCK r C hu hr hC D basis T hT x
      U hU ρ B hρ hB hsecond ha ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ y, Φ (q, y) ^ 2 ∂μ ∂(ν).prod P :=
  GivenWhiteScalarIntegral.process_energy μ D basis T Φ hm
    (measurable_scalar p hp T x U hU) (adapted_scalar μ p D T x U ha) T le_rfl

/-- Actual terminal variance is the norm of the original physical scalar product L² class. -/
theorem value_energy_norm :
    (∫ ω, value μ p hp hsym hCK r C hu hr hC D basis T hT x
      U hU ρ B hρ hB hsecond ha ω ^ 2 ∂P) = ‖(hm).toLp Φ‖ ^ 2 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [value_energy μ p hp hsym hCK r C hu hr hC D basis T hT x U hU ρ B hρ hB hsecond ha]
  calc
    _ = ∫ q, Φ q ^ 2 ∂((ν).prod P).prod μ := (integral_prod _ (hm).integrable_sq).symm
    _ = ‖(hm).toLp Φ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [(hm).coeFn_toLp] with q hq
      rw [hq, pow_two]

/-- Actual original white variance has the separate source Gamma(1-r) and rho^(-(1-r)) bound. -/
theorem value_energy_le :
    ENNReal.ofReal (∫ ω, value μ p hp hsym hCK r C hu hr hC D basis T hT x
      U hU ρ B hρ hB hsecond ha ω ^ 2 ∂P) ≤
      ENNReal.ofReal (B * (C * 2 ^ (-r)) * Real.exp (ρ * T) *
        ((1 / ρ) ^ (-r + 1) * Real.Gamma (-r + 1))) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [value_energy_norm μ p hp hsym hCK r C hu hr hC D basis T hT x
    U hU ρ B hρ hB hsecond ha, JointCovarianceNormBound.norm_sq]
  have hs (u : ℝ) : ‖u‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (u ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have he : (∫⁻ q, ‖(hm).toLp Φ q‖ₑ ^ (2 : ℝ) ∂((ν).prod P).prod μ) =
      ∫⁻ q, ENNReal.ofReal (Φ q ^ 2) ∂((ν).prod P).prod μ := by
    apply lintegral_congr_ae
    filter_upwards [(hm).coeFn_toLp] with q hq
    rw [hq, hs]
  rw [he]
  exact (lintegral_mono' (Measure.prod_mono
    (Measure.prod_mono (local_le T) le_rfl) le_rfl) le_rfl).trans
      (TimeWeightedWhiteHeatEnergy.exponential_bound P μ p hp hsym hCK r C hu hr hC
        T hT x U hU ρ B hρ hB hsecond)

end BCCK.GivenRandomWhiteHeatConvolution
