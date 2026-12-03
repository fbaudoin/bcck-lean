module

public import PAM.LocallyPredictableLp

/-!
# Scalar predictable fields and continuous deterministic multipliers

Actual scalar coefficients need only have finite expected L² energy on every
finite horizon. Tensoring with a fixed vector and multiplication by a continuous
deterministic time function preserve this domain.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.PredictableScalarMultiplier

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))

/-- A finite-horizon scalar L² field remains L² after tensoring with a fixed vector. -/
theorem memLp_horizon_smul (u : ℝ≥0 → Ω → ℝ) (v : E)
    (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) (t : ℝ≥0) :
    MemLp ((Ioc 0 t ×ˢ univ).indicator
      (fun p : ℝ≥0 × Ω ↦ u p.1 p.2 • v)) 2
        (HilbertStepEnergy.timeMeasure.prod μ) := by
  convert (hlocal t).continuousLinearMap_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v) using 1
  funext p
  by_cases hp : p ∈ Ioc 0 t ×ˢ (univ : Set Ω) <;> simp [hp, Function.uncurry]

/-- An actual scalar predictable coefficient defines a local spatial tensor field. -/
def tensor (u : ℝ≥0 → Ω → ℝ) (hu : IsStronglyPredictable 𝓕 u)
    (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) (v : E) :
    LocallyPredictableLp.Space E 𝓕 μ :=
  LocallyPredictableLp.ofField 𝓕 μ (fun s ω ↦ u s ω • v) (hu.smul_const v)
    (memLp_horizon_smul u v hlocal)

/-- The tensor constructor retains the actual coefficient field product a.e. -/
theorem tensor_ae_eq (u : ℝ≥0 → Ω → ℝ) (hu : IsStronglyPredictable 𝓕 u)
    (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) (v : E) :
    (tensor 𝓕 u hu hlocal v).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p : ℝ≥0 × Ω ↦ u p.1 p.2 • v) :=
  LocallyPredictableLp.ofField_ae_eq 𝓕 μ _ _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Time projection is measurable for the original predictable sigma algebra. -/
theorem measurable_time : Measurable[𝓕.predictable]
    (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  apply measurable_of_Ioi
  intro t
  simpa only [← prod_univ] using measurableSet_predictable_Ioi_prod (𝓕 := 𝓕)
    (MeasurableSet.univ : MeasurableSet[𝓕 t] (univ : Set Ω))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Continuous deterministic time functions are strongly predictable. -/
theorem stronglyPredictable_time {k : ℝ≥0 → ℝ} (hk : Continuous k) :
    IsStronglyPredictable 𝓕 (fun s (_ : Ω) ↦ k s) :=
  (hk.measurable.comp (measurable_time 𝓕)).stronglyMeasurable

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A continuous deterministic multiplier preserves scalar predictability. -/
theorem stronglyPredictable_mul {k : ℝ≥0 → ℝ} (hk : Continuous k)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyPredictable 𝓕 u) :
    IsStronglyPredictable 𝓕 (fun s ω ↦ k s * u s ω) :=
  (stronglyPredictable_time 𝓕 hk).mul hu

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Compact time bounds, rather than a global coefficient bound, preserve each
finite-horizon scalar L² condition. -/
theorem memLp_horizon_mul {k : ℝ≥0 → ℝ} (hk : Continuous k)
    (u : ℝ≥0 → Ω → ℝ) (hu : IsStronglyPredictable 𝓕 u)
    (hlocal : ∀ t : ℝ≥0, MemLp ((Ioc 0 t ×ˢ univ).indicator (Function.uncurry u)) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) (t : ℝ≥0) :
    MemLp ((Ioc 0 t ×ˢ univ).indicator
      (fun p : ℝ≥0 × Ω ↦ k p.1 * u p.1 p.2)) 2
        (HilbertStepEnergy.timeMeasure.prod μ) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk.continuousOn
    (s := Icc 0 t)
  apply (hlocal t).of_le_mul (c := C)
    (((stronglyPredictable_mul 𝓕 hk hu).mono
      (PredictableHilbertLp.predictable_le 𝓕)).aestronglyMeasurable.indicator
        (measurableSet_Ioc.prod MeasurableSet.univ))
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ Ioc 0 t ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hp]
    change ‖k p.1 * u p.1 p.2‖ ≤ C * ‖u p.1 p.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC p.1 ⟨hp.1.1.le, hp.1.2⟩) (norm_nonneg _)
  · simp [hp]

end PAM.PredictableScalarMultiplier
