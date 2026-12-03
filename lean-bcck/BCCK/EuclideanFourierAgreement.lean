module
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Classical and unitary Fourier transforms on integrable L² test functions -/

@[expose] public section

open MeasureTheory Real
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanFourierAgreement

/-- The unitary L² Fourier transform has the classical Fourier representative
when both the input and its classical transform belong to the stated spaces. -/
theorem unitary_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℂ) (hf1 : Integrable f) (hf2 : MemLp f 2) (hg2 : MemLp (𝓕 f) 2) :
    (𝓕 (hf2.toLp f)) = hg2.toLp (𝓕 f) := by
  have hι : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure E)) (p := 2))
  apply hι
  change (Lp.toTemperedDistribution (𝓕 (hf2.toLp f)) : 𝓢'(E, ℂ)) =
    Lp.toTemperedDistribution (hg2.toLp (𝓕 f))
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext g
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have hpair : (∫ x, 𝓕 g x * f x) = ∫ ξ, g ξ * (𝓕 f) ξ := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E)
      continuous_fourierChar continuous_inner g.integrable hf1
  change (∫ x, (𝓕 g) x * (hf2.toLp f) x) =
    ∫ x, g x * (hg2.toLp (𝓕 f)) x
  calc
    _ = (∫ x, (𝓕 g) x * f x) := by
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, g x * (𝓕 f) x := hpair
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx]

end BCCK.EuclideanFourierAgreement
