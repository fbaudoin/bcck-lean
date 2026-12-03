module

public import BCCK.WhiteScalarMomentEnergy
public import BCCK.WhiteHeatConvolution
public import BCCK.HeatExponentialEnergy

/-! # Genuine white heat moment energy and its singular Laplace majorant -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.TimeWeightedWhiteHeatEnergy
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  (P : Measure Ω) [SFinite P] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))

include hp hsym hCK hu in
/-- White spatial energy gives the exact time-dependent lag-power estimate. -/
theorem energy_le (T : ℝ) (x : X) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
    (M : ℝ → ℝ)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal (M s)) :
    (∫⁻ q : (ℝ × Ω) × X,
      ENNReal.ofReal (RandomCovarianceEnergy.temporalWeighted
        (AdditiveHeatConvolution.kernel p T x) U q ^ 2)
      ∂(TemporalNoise.timeMeasure.prod P).prod μ) ≤
      ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (M s) *
        ENNReal.ofReal ((C * 2 ^ (-r)) * (T - s) ^ (-r)) := by
  let g := AdditiveHeatConvolution.kernel p T x
  let V := RandomHeatConvolutionEnergy.cutoff T U
  have hVs : ∀ s y, (∫⁻ ω, ENNReal.ofReal (V ((s, ω), y) ^ 2) ∂P) ≤
      ENNReal.ofReal (M s) := by
    intro s y
    by_cases hs : s ∈ Ioo (0 : ℝ) T
    · simpa only [V, RandomHeatConvolutionEnergy.cutoff, ite_eq_left hs] using hsecond s hs y
    · simp only [V, RandomHeatConvolutionEnergy.cutoff, ite_eq_right hs,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, lintegral_zero, zero_le]
  have he := WhiteScalarMomentEnergy.energy_le TemporalNoise.timeMeasure P μ g
    (AdditiveHeatConvolution.measurable_kernel p hp T x) V
    (RandomHeatConvolutionEnergy.measurable_cutoff T hU) M (Eventually.of_forall hVs)
  change (∫⁻ q, ENNReal.ofReal (RandomCovarianceEnergy.temporalWeighted g V q ^ 2)
    ∂(TemporalNoise.timeMeasure.prod P).prod μ) ≤ _ at he
  rw [RandomHeatConvolutionEnergy.weighted_cutoff] at he
  apply he.trans
  have hcut : Ioo (0 : ℝ) T ∩ Ioi 0 = Ioo 0 T := inter_eq_left.mpr (fun _ hs ↦ hs.1)
  rw [← hcut, ← Measure.restrict_restrict measurableSet_Ioo]
  change (∫⁻ s, ENNReal.ofReal (M s) * (∫⁻ y, ENNReal.ofReal (g (s, y) ^ 2) ∂μ)
    ∂TemporalNoise.timeMeasure) ≤ ∫⁻ s in Ioo (0 : ℝ) T, _ ∂TemporalNoise.timeMeasure
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro s
  dsimp only
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · rw [indicator_of_mem hs]
    have hi := (WhiteHeatConvolution.memLp_section μ p hp hsym hCK T s x).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ ↦ sq_nonneg _))]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hb := WhiteHeatConvolution.section_sq_le μ p hp hsym hCK r C hu T s x
    simpa only [indicator_of_mem hs] using hb
  · rw [indicator_of_notMem hs]
    have hg : (fun y ↦ g (s, y)) = 0 := by
      funext y
      simp only [g, AdditiveHeatConvolution.kernel, ite_eq_right hs, Pi.zero_apply]
    have hg' (y : X) : g (s, y) = 0 := congrFun hg y
    simp only [hg', zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, lintegral_zero, mul_zero, le_refl]

include hp hsym hCK hu in
/-- Finite original white energy has the source rho^(-(1-r))*Gamma(1-r) scaling. -/
theorem exponential_bound (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X)
    (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
    (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal (B * Real.exp (ρ * s))) :
    (∫⁻ q : (ℝ × Ω) × X,
      ENNReal.ofReal (RandomCovarianceEnergy.temporalWeighted
        (AdditiveHeatConvolution.kernel p T x) U q ^ 2)
      ∂(TemporalNoise.timeMeasure.prod P).prod μ) ≤
      ENNReal.ofReal (B * (C * 2 ^ (-r)) * Real.exp (ρ * T) *
        ((1 / ρ) ^ (-r + 1) * Real.Gamma (-r + 1))) :=
  (energy_le P μ p hp hsym hCK r C hu T x U hU _ hsecond).trans
    (HeatExponentialEnergy.integral_le (-r) ρ (C * 2 ^ (-r)) B T (by linarith) hρ
      (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)) hB hT)

include hp hsym hCK hu in
/-- Genuine original scalar product L² follows from actual before-terminal moment domination. -/
theorem memLp_exponential (hr : r < 1) (hC : 0 ≤ C) (T : ℝ) (hT : 0 < T) (x : X)
    (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
    (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal (B * Real.exp (ρ * s))) :
    MemLp (RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U) 2
      ((TemporalNoise.timeMeasure.prod P).prod μ) := by
  have hm := RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p hp T x) hU
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  have he := (exponential_bound P μ p hp hsym hCK r C hu hr hC T hT x U hU
    ρ B hρ hB hsecond).trans_lt ENNReal.ofReal_lt_top
  change (∫⁻ q, ‖RandomCovarianceEnergy.temporalWeighted
    (AdditiveHeatConvolution.kernel p T x) U q ^ 2‖ₑ ∂(TemporalNoise.timeMeasure.prod P).prod μ) < ∞
  simpa only [Real.enorm_eq_ofReal_abs, abs_sq] using he

end BCCK.TimeWeightedWhiteHeatEnergy
