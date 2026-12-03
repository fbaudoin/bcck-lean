module
public import BCCK.RandomCovarianceEnergy
public import BCCK.AdditiveHeatConvolution

/-! # Finite-horizon expected energy of the literal random heat convolution

Only moments strictly before the terminal time are used. The cutoff of the
random coefficient leaves the actual heat integrand unchanged. This is an
energy and full spatial admissibility result; predictability is separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.RandomHeatConvolutionEnergy

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- The original coefficient cut off only outside the actual terminal horizon. -/
def cutoff (T : ℝ) (U : (ℝ × Ω) × X → ℝ) (q : (ℝ × Ω) × X) : ℝ :=
  if q.1.1 ∈ Ioo (0 : ℝ) T then U q else 0

/-- No Hilbert-valued measurability premise is needed for the original scalar cutoff. -/
theorem measurable_cutoff (T : ℝ) {U : (ℝ × Ω) × X → ℝ} (hU : Measurable U) :
    Measurable (cutoff T U) :=
  Measurable.ite (measurable_fst.fst measurableSet_Ioo) hU measurable_const

omit [MeasurableSpace Ω] [MeasurableSpace X] in
/-- Outside the terminal horizon the genuine heat weight is zero already. -/
theorem weighted_cutoff (p : ℝ → X → X → ℝ) (T : ℝ) (x : X)
    (U : (ℝ × Ω) × X → ℝ) :
    RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) (cutoff T U) =
      RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U := by
  funext q
  by_cases hq : q.1.1 ∈ Ioo (0 : ℝ) T
  · simp only [RandomCovarianceEnergy.temporalWeighted, cutoff, ite_eq_left hq]
  · simp only [RandomCovarianceEnergy.temporalWeighted, AdditiveHeatConvolution.kernel,
      cutoff, ite_eq_right hq, zero_mul]

omit [MeasurableSpace X] in
/-- Finite-horizon moments suffice; zero extension supplies no assumption at later times. -/
theorem second_cutoff (P : Measure Ω) (T : ℝ) (U : (ℝ × Ω) × X → ℝ)
    (M : ℝ)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    ∀ s y, (∫⁻ ω, ENNReal.ofReal (cutoff T U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M := by
  intro s y
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · simpa only [cutoff, ite_eq_left hs] using hsecond s hs y
  · simp only [cutoff, ite_eq_right hs, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, lintegral_zero, zero_le]

variable (P : Measure Ω) [SFinite P] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) => p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z => p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

include hp
/-- The literal random heat integrand has expected energy at most M times its deterministic energy. -/
theorem energy_le (γ T : ℝ) (x : X) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
    (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ
      (K := RieszKernel.kernel γ p)
      (RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U) ≤
      ENNReal.ofReal M * AdmissibleJointFields.energy TemporalNoise.timeMeasure μ
        (K := RieszKernel.kernel γ p) (AdditiveHeatConvolution.kernel p T x) := by
  rw [← weighted_cutoff p T x U]
  exact RandomCovarianceEnergy.energy_temporal_weighted_le P μ (RieszKernel.measurable γ p hp)
    TemporalNoise.timeMeasure _ (AdditiveHeatConvolution.measurable_kernel p hp T x)
    _ (measurable_cutoff T hU) M hM
    (Filter.Eventually.of_forall (second_cutoff P T U M hsecond))

include hn hmass hsym hCK hu
/-- Exact fixed Gamma/Dalang majorant for the original random heat integrand. -/
theorem energy_bound (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X)
    (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ
      (K := RieszKernel.kernel γ p)
      (RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U) ≤
      ENNReal.ofReal M * ENNReal.ofReal
        (((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
          T ^ (2 * γ - r + 1) / (2 * γ - r + 1)) :=
  (energy_le P μ p hp γ T x U hU M hM hsecond).trans
    (mul_le_mul' le_rfl
      (AdditiveHeatConvolution.energy_kernel_le μ p hp hn hmass hsym hCK r C hu
        γ hγ h2γr hC hD T hT x))

/-- The genuine random heat integrand lies in the full original test class a.e. and its signed potential is product L². -/
theorem membership (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X)
    (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U) (M : ℝ) (hM : 0 ≤ M)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal M) :
    let Φ := RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U
    (∀ᵐ q ∂TemporalNoise.timeMeasure.prod P,
      AdmissibleTests.Admissible μ (RieszKernel.kernel γ p) (fun y => Φ (q, y))) ∧
      MemLp (AdmissibleJointFields.physical μ (K := RieszKernel.kernel γ p) Φ) 2
        ((TemporalNoise.timeMeasure.prod P).prod μ) := by
  apply JointCovarianceEnergy.membership_of_energy μ (RieszKernel.measurable γ p hp)
    (TemporalNoise.timeMeasure.prod P)
    (RandomCovarianceEnergy.measurable_temporalWeighted
      (AdditiveHeatConvolution.measurable_kernel p hp T x) hU)
  exact (energy_bound P μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD T hT x U hU M hM hsecond).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

end BCCK.RandomHeatConvolutionEnergy
