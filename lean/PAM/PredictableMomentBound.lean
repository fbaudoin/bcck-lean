module

public import PAM.PredictableScalarMultiplier

/-!
# Local scalar energy from finite-horizon second-moment bounds

The manuscript's uniform second-moment condition implies the scalar local
product-L² condition used by the actual single-site stochastic integrals.
Only predictable measurability and finite second moments of time sections
are needed; no covariance nondegeneracy or pathwise coefficient bound is used.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PAM.PredictableMomentBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
variable (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))

/-- A uniform second-moment bound on a deterministic horizon gives the actual
scalar product-L² membership required by the stochastic-integral construction. -/
theorem memLp_horizon_of_moment_bound (u : ℝ≥0 → Ω → ℝ)
    (hu : IsStronglyPredictable 𝓕 u) (hsec : ∀ t, MemLp (u t) 2 μ)
    (T : ℝ≥0) (M : ℝ)
    (hbound : ∀ t ≤ T, (∫ ω, (u t ω) ^ 2 ∂μ) ≤ M) :
    MemLp ((Ioc 0 T ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  let f := (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)
  have hf : StronglyMeasurable f :=
    (hu.mono (PredictableHilbertLp.predictable_le 𝓕)).indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hf.norm.pow 2).aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioc 0 T
    · simpa [f, ht] using (hsec t).integrable_norm_pow (by norm_num : 2 ≠ 0)
    · simp [f, ht]
  · have hmajor : Integrable ((Ioc 0 T).indicator (fun _ : ℝ≥0 ↦ |M|))
        HilbertStepEnergy.timeMeasure := by
      apply (integrable_indicator_iff measurableSet_Ioc).mpr
      exact integrableOn_const (by
        rw [HilbertStepEnergy.timeMeasure_Ioc]
        exact ENNReal.ofReal_ne_top)
    apply hmajor.mono' ((hf.norm.pow 2).norm.integral_prod_right').aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro t
    by_cases ht : t ∈ Ioc 0 T
    · have hnonneg : 0 ≤ ∫ ω, (u t ω) ^ 2 ∂μ := integral_nonneg (fun _ ↦ sq_nonneg _)
      simpa [f, ht, Real.norm_eq_abs, abs_pow, abs_of_nonneg hnonneg] using
        (hbound t ht.2).trans (le_abs_self M)
    · simp [f, ht]

end PAM.PredictableMomentBound
