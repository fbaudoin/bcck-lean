module

public import BCCK.TimeWeightedCovarianceEnergy
public import BCCK.RandomHeatConvolutionEnergy

/-! # Original heat convolution energy with the actual time-dependent moment bound

The source M_k(s) stays inside the time integral. Only original coefficient
moments strictly before the terminal time are used.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.TimeWeightedHeatEnergy
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  (P : Measure Ω) [SFinite P] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

include hp hn hmass hsym hCK hu in
/-- The original positive-order heat kernel derives the precise time-dependent recursion majorant. -/
theorem energy_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (T : ℝ) (x : X) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
    (M : ℝ → ℝ) (hM : ∀ s, 0 ≤ M s)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤ ENNReal.ofReal (M s)) :
    AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ
      (K := RieszKernel.kernel γ p)
      (RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U) ≤
      ∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (M s) *
        ENNReal.ofReal (((C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)) *
          (T - s) ^ (2 * γ - r)) := by
  let g := AdditiveHeatConvolution.kernel p T x
  let V := RandomHeatConvolutionEnergy.cutoff T U
  have hVs : ∀ s y, (∫⁻ ω, ENNReal.ofReal (V ((s, ω), y) ^ 2) ∂P) ≤
      ENNReal.ofReal (M s) := by
    intro s y
    by_cases hs : s ∈ Ioo (0 : ℝ) T
    · simpa only [V, RandomHeatConvolutionEnergy.cutoff, ite_eq_left hs] using hsecond s hs y
    · simp only [V, RandomHeatConvolutionEnergy.cutoff, ite_eq_right hs,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, lintegral_zero, zero_le]
  have he := TimeWeightedCovarianceEnergy.energy_le TemporalNoise.timeMeasure P μ
    (RieszKernel.measurable γ p hp) g (AdditiveHeatConvolution.measurable_kernel p hp T x)
    V (RandomHeatConvolutionEnergy.measurable_cutoff T hU) M
    (Eventually.of_forall hM) (Eventually.of_forall hVs)
  change AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ
    (K := RieszKernel.kernel γ p) (RandomCovarianceEnergy.temporalWeighted g V) ≤ _ at he
  rw [RandomHeatConvolutionEnergy.weighted_cutoff] at he
  apply he.trans
  have hcut : Ioo (0 : ℝ) T ∩ Ioi 0 = Ioo 0 T := inter_eq_left.mpr (fun _ hs ↦ hs.1)
  rw [← hcut, ← Measure.restrict_restrict measurableSet_Ioo]
  change (∫⁻ s, ENNReal.ofReal (M s) * AdmissibleTests.energy μ (RieszKernel.kernel γ p)
    (fun y ↦ g (s, y)) ∂TemporalNoise.timeMeasure) ≤
      ∫⁻ s in Ioo (0 : ℝ) T, _ ∂TemporalNoise.timeMeasure
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_mono
  intro s
  dsimp only
  by_cases hs : s ∈ Ioo (0 : ℝ) T
  · rw [indicator_of_mem hs]
    have hg : (fun y ↦ g (s, y)) = p (T - s) x := by
      funext y
      simp only [g, AdditiveHeatConvolution.kernel, ite_eq_left hs]
    rw [hg, AdditiveHeatConvolution.energy_row μ p hp hn hmass hsym hCK r C hu
      γ hγ h2γr hC (T - s) (sub_pos.mpr hs.2) x]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hb := RieszHeatRows.norm_row_sq_le μ p hp hn hmass hsym hCK r C hu
      γ hγ h2γr hC (T - s) (sub_pos.mpr hs.2) x
    rw [Real.mul_rpow (by norm_num) (sub_pos.mpr hs.2).le] at hb
    simpa only [mul_assoc] using hb
  · rw [indicator_of_notMem hs]
    have hg : (fun y ↦ g (s, y)) = 0 := by
      funext y
      simp only [g, AdditiveHeatConvolution.kernel, ite_eq_right hs, Pi.zero_apply]
    rw [hg]
    simp

end BCCK.TimeWeightedHeatEnergy
