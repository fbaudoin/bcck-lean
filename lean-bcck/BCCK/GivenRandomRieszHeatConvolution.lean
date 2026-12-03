module

public import BCCK.GivenScalarIntegral
public import BCCK.HeatExponentialEnergy
public import BCCK.JointCovarianceNormBound

/-! # Actual original-noise random Riesz heat convolution

The genuine exponential moment estimate derives local full spatial
admissibility and signed-potential L². Original scalar adaptation then supplies
the actual continuous Itô integral on the unchanged given probability space.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace BCCK.GivenRandomRieszHeatConvolution
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
  (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
    (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤
      ENNReal.ofReal (B * Real.exp (ρ * s)))
local notation "hK" => RieszKernel.measurable γ p hp
local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U

include hp hU in
/-- The actual scalar terminal heat coefficient retains original joint measurability. -/
theorem measurable_scalar : Measurable Φ :=
  RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p hp T x) hU

include hp hU D hn hmass hsym hCK hu hγ h2γr hC hD hT hρ hB hsecond in
omit [P.IsComplete] in
/-- Actual source moment domination proves full expected absolute energy finite. -/
theorem energy_lt_top : AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ
    (K := RieszKernel.kernel γ p) Φ < ∞ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (HeatExponentialEnergy.heat_energy_le P μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD T hT x U hU ρ B hρ hB hsecond).trans_lt ENNReal.ofReal_lt_top

/-- The actual local-time measure is a restriction of original positive Lebesgue time. -/
theorem local_le : ν ≤ TemporalNoise.timeMeasure := by
  exact Measure.restrict_mono Ioc_subset_Ioi_self le_rfl

include hp hU D hn hmass hsym hCK hu hγ h2γr hC hD hT hρ hB hsecond in
omit [P.IsComplete] in
/-- Moment domination derives both original local full-class and weak signed-potential membership. -/
theorem membership :
    (∀ᵐ q ∂(ν).prod P, AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (fun y ↦ Φ (q, y))) ∧
      MemLp (AdmissibleJointFields.physical μ (K := RieszKernel.kernel γ p) Φ) 2
        (((ν).prod P).prod μ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hglobal := JointCovarianceEnergy.membership_of_energy μ hK
    (TemporalNoise.timeMeasure.prod P) (measurable_scalar p hp T x U hU)
    (energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D T hT x U hU
      ρ B hρ hB hsecond)
  have hle := Measure.prod_mono (local_le T) (le_rfl : P ≤ P)
  exact ⟨hglobal.1.filter_mono (ae_mono hle),
    hglobal.2.mono_measure (Measure.prod_mono hle le_rfl)⟩

variable (ha : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
  AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s, ω), y)) P)

include ha in
/-- Actual original scalar adaptation is preserved by the deterministic terminal heat weight. -/
theorem adapted_scalar : ∀ᵐ s ∂ν, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ ((s, ω), y)) P := by
  filter_upwards [ha] with s hs
  filter_upwards [hs] with y hy
  exact hy.const_mul (AdditiveHeatConvolution.kernel p T x (s, y))

local notation "hm" => membership μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D T hT x
  U hU ρ B hρ hB hsecond

/-- Actual continuous fixed-terminal random heat integral on the original given Ω/P. -/
def process : ℝ≥0 → Ω → ℝ :=
  GivenScalarIntegral.process μ hK D basis T Φ hm.2 (measurable_scalar p hp T x U hU) hm.1
    (adapted_scalar μ p hp γ D T x U ha)

/-- Every selected path of this genuine fixed-terminal Itô integral is continuous. -/
theorem continuous_process (ω : Ω) :
    Continuous (fun t ↦ process μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
      U hU ρ B hρ hB hsecond ha t ω) :=
  GivenScalarIntegral.continuous_process μ hK D basis T Φ hm.2
    (measurable_scalar p hp T x U hU) hm.1 (adapted_scalar μ p hp γ D T x U ha) ω

/-- The fixed-terminal process is a martingale in the actual original completed natural past. -/
theorem martingale_process :
    Martingale (process μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
      U hU ρ B hρ hB hsecond ha) D.filtration P :=
  GivenScalarIntegral.martingale_process μ hK D basis T Φ hm.2
    (measurable_scalar p hp T x U hU) hm.1 (adapted_scalar μ p hp γ D T x U ha)

/-- The actual terminal random heat convolution on the unchanged original sample space. -/
def value : Ω → ℝ := process μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
  U hU ρ B hρ hB hsecond ha T

/-- The terminal convolution is measurable in its literal original completed past. -/
theorem measurable_value : Measurable[D.filtration T]
    (value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
      U hU ρ B hρ hB hsecond ha) :=
  ((martingale_process μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
    U hU ρ B hρ hB hsecond ha).1 T).measurable

/-- Exact original signed covariance energy of the genuine random heat convolution. -/
theorem value_energy :
    (∫ ω, value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
      U hU ρ B hρ hB hsecond ha ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ y, ∫ z, Φ (q, y) * Φ (q, z) *
        (AdmissibleTests.covariance μ (RieszKernel.kernel γ p) y z).toReal ∂μ ∂μ ∂(ν).prod P :=
  GivenScalarIntegral.process_energy μ hK D basis T Φ hm.2
    (measurable_scalar p hp T x U hU) hm.1 (adapted_scalar μ p hp γ D T x U ha) T le_rfl

/-- Terminal variance is exactly the norm of its derived original local covariance field. -/
theorem value_energy_norm :
    (∫ ω, value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
      U hU ρ B hρ hB hsecond ha ω ^ 2 ∂P) =
      (let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
       ‖AdmissibleJointFields.field ((ν).prod P) μ hK Φ hm.2‖ ^ 2) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [value_energy μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
    U hU ρ B hρ hB hsecond ha,
    ← AdmissibleJointFields.inner_fields ((ν).prod P) μ hK hm.2 hm.2 hm.1 hm.1,
    real_inner_self_eq_norm_sq]

/-- The actual original random convolution satisfies the source exponential/Gamma variance bound. -/
theorem value_energy_le :
    ENNReal.ofReal (∫ ω, value μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
      U hU ρ B hρ hB hsecond ha ω ^ 2 ∂P) ≤
      ENNReal.ofReal (B * HeatExponentialEnergy.coefficient γ r C * Real.exp (ρ * T) *
        ((1 / ρ) ^ (2 * γ - r + 1) * Real.Gamma (2 * γ - r + 1))) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [value_energy_norm μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD D basis T hT x
    U hU ρ B hρ hB hsecond ha]
  refine (JointCovarianceNormBound.field_norm_sq_le ((ν).prod P) μ hK Φ
    (measurable_scalar p hp T x U hU) hm.2 hm.1).trans ?_
  have hle : AdmissibleJointFields.energy ((ν).prod P) μ (K := RieszKernel.kernel γ p) Φ ≤
      AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ (K := RieszKernel.kernel γ p) Φ :=
    lintegral_mono' (Measure.prod_mono (local_le T) le_rfl) le_rfl
  exact hle.trans (HeatExponentialEnergy.heat_energy_le P μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD T hT x U hU ρ B hρ hB hsecond)

end BCCK.GivenRandomRieszHeatConvolution
