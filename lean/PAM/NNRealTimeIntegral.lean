module

public import PAM.HilbertStepEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Transport between nonnegative and real time integration

The stochastic integral uses Lebesgue measure pulled back to `ℝ≥0`. These
identities identify its deterministic horizon integrals with the real interval
integrals used by the heat-source theory, including time zero.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace PAM.NNRealTimeIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonnegative-time horizon has exactly the original real Lebesgue integral. -/
theorem integral_Ioc (f : ℝ → E) (a b : ℝ≥0) :
    (∫ s in Ioc a b, f (s : ℝ) ∂HilbertStepEnergy.timeMeasure) =
      ∫ s in Ioc (a : ℝ) (b : ℝ), f s := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hs : Ioc (a : ℝ) (b : ℝ) ⊆ range NNReal.toReal := by
    intro s hs
    exact ⟨⟨s, a.property.trans hs.1.le⟩, rfl⟩
  calc
    _ = ∫ s in Ioc (a : ℝ) (b : ℝ), f s
        ∂Measure.map NNReal.toReal HilbertStepEnergy.timeMeasure :=
      (he.setIntegral_map f (Ioc (a : ℝ) (b : ℝ))).symm
    _ = _ := by
      rw [HilbertStepEnergy.timeMeasure, he.map_comap,
        Measure.restrict_restrict_of_subset hs]

omit [NormedSpace ℝ E] in
/-- Real and nonnegative-time section integrability are equivalent on each horizon. -/
theorem integrableOn_Ioc_iff (f : ℝ → E) (a b : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc a b)
      HilbertStepEnergy.timeMeasure ↔ IntegrableOn f (Ioc (a : ℝ) (b : ℝ)) := by
  have he := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hs : Ioc (a : ℝ) (b : ℝ) ⊆ range NNReal.toReal := by
    intro s hs
    exact ⟨⟨s, a.property.trans hs.1.le⟩, rfl⟩
  exact (he.integrableOn_iff_comap hs).symm

/-- The stochastic nonnegative-time horizon equals the deterministic interval integral. -/
theorem integral_eq_intervalIntegral (f : ℝ → E) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, f (s : ℝ) ∂HilbertStepEnergy.timeMeasure) =
      ∫ s in (0 : ℝ)..(t : ℝ), f s := by
  rw [integral_Ioc, NNReal.coe_zero]
  exact (intervalIntegral.integral_of_le (f := f) (μ := volume) t.property).symm

/-- The stochastic horizon also agrees with the real open interval integral. -/
theorem integral_eq_integral_Ioo (f : ℝ → E) (t : ℝ≥0) :
    (∫ s in Ioc 0 t, f (s : ℝ) ∂HilbertStepEnergy.timeMeasure) =
      ∫ s in Ioo (0 : ℝ) (t : ℝ), f s := by
  rw [integral_Ioc, NNReal.coe_zero, integral_Ioc_eq_integral_Ioo]

omit [NormedSpace ℝ E] in
/-- Genuine stochastic-horizon integrability transports to real interval integrability. -/
theorem integrableOn_iff_intervalIntegrable (f : ℝ → E) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure ↔ IntervalIntegrable f volume 0 (t : ℝ) := by
  rw [integrableOn_Ioc_iff, NNReal.coe_zero]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (f := f) (μ := volume)
    t.property).symm

end PAM.NNRealTimeIntegral
