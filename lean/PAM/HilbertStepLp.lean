module

public import PAM.HilbertStepEnergy
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-measure L² for finite spatial steps

Finite random rows belong to L² on nonnegative time times the sample space.
No separation of their time intervals is needed for membership. The squared
norm is product integrable, so the time/expectation identity is genuine Fubini.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace PAM.HilbertStepLp

/-- Nonnegative Lebesgue time is sigma finite, including its endpoint zero. -/
instance timeMeasure_sigmaFinite : SigmaFinite HilbertStepEnergy.timeMeasure := by
  have : IsFiniteMeasureOnCompacts (Measure.comap NNReal.toReal volume) :=
    IsFiniteMeasureOnCompacts.comap' volume NNReal.continuous_coe
      NNReal.isClosedEmbedding_coe.measurableEmbedding
  change SigmaFinite (Measure.comap NNReal.toReal volume)
  infer_instance

/-- Every time singleton has zero Lebesgue measure, including time zero. -/
theorem timeMeasure_singleton (t : ℝ≥0) : HilbertStepEnergy.timeMeasure {t} = 0 := by
  rw [HilbertStepEnergy.timeMeasure,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply, Set.image_singleton]
  exact Real.volume_singleton

variable {Ω E κ : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} [SFinite μ]

omit [NormedAddCommGroup E] in
/-- The entire initial sample slice is product null; arbitrary initial values
are irrelevant to the product L² class. -/
theorem initial_slice_null (s : Set Ω) :
    (HilbertStepEnergy.timeMeasure.prod μ) ({0} ×ˢ s) = 0 := by
  rw [Measure.prod_prod, timeMeasure_singleton, zero_mul]

/-- A single finite time row with an arbitrary L² random coefficient is L²
for the actual product measure. Empty intervals are allowed. -/
theorem memLp_row (a b : ℝ≥0) (X : Ω → E) (hX : MemLp X 2 μ) :
    MemLp (fun p : ℝ≥0 × Ω ↦ (Ioc a b).indicator (fun _ ↦ X p.2) p.1) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  let f : ℝ≥0 × Ω → E := fun p ↦ (Ioc a b).indicator (fun _ ↦ X p.2) p.1
  have hf : AEStronglyMeasurable f (HilbertStepEnergy.timeMeasure.prod μ) := by
    have h := hX.aestronglyMeasurable.comp_snd (μ := HilbertStepEnergy.timeMeasure)
    convert h.indicator ((measurableSet_Ioc (a := a) (b := b)).preimage
      (measurable_fst : Measurable (Prod.fst : ℝ≥0 × Ω → ℝ≥0))) using 1
    funext p
    by_cases hp : p.1 ∈ Ioc a b <;> simp [f, hp]
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  apply (integrable_prod_iff (hf.norm.pow 2)).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun t ↦ by
      change Integrable (fun ω ↦ ‖f (t, ω)‖ ^ 2) μ
      by_cases ht : t ∈ Ioc a b
      · simpa [f, indicator_of_mem ht] using hX.integrable_norm_pow (by norm_num : 2 ≠ 0)
      · simp only [f, indicator_of_notMem ht, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact integrable_zero _ _ _)
  · change Integrable (fun t ↦ ∫ ω, ‖‖f (t, ω)‖ ^ 2‖ ∂μ) _
    have heq : (fun t ↦ ∫ ω, ‖‖f (t, ω)‖ ^ 2‖ ∂μ) =
        (Ioc a b).indicator (fun _ ↦ ∫ ω, ‖X ω‖ ^ 2 ∂μ) := by
      funext t
      by_cases ht : t ∈ Ioc a b
      · simp [f, ht, norm_pow]
      · simp [f, ht]
    rw [heq]
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by
      rw [HilbertStepEnergy.timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top)

/-- Finite spatial step fields are genuine product-measure L² functions;
overlapping intervals and repeated rows are permitted. -/
theorem memLp_field (I : Finset κ) (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hX : ∀ i ∈ I, MemLp (X i) 2 μ) :
    MemLp (fun p : ℝ≥0 × Ω ↦ HilbertStepEnergy.field I a b X p.1 p.2) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  exact memLp_finsetSum I (fun i hi ↦ memLp_row (a i) (b i) (X i) (hX i hi))

/-- The squared spatial norm of the finite field is product integrable. -/
theorem integrable_norm_field_sq (I : Finset κ) (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hX : ∀ i ∈ I, MemLp (X i) 2 μ) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ‖HilbertStepEnergy.field I a b X p.1 p.2‖ ^ 2)
      (HilbertStepEnergy.timeMeasure.prod μ) :=
  (memLp_field I a b X hX).integrable_norm_pow (by norm_num : 2 ≠ 0)

/-- Fubini identifies product squared norm with the actual time integral
of the expected squared spatial norm, with integrability already established. -/
theorem integral_norm_field_sq (I : Finset κ) (a b : κ → ℝ≥0) (X : κ → Ω → E)
    (hX : ∀ i ∈ I, MemLp (X i) 2 μ) :
    (∫ p : ℝ≥0 × Ω, ‖HilbertStepEnergy.field I a b X p.1 p.2‖ ^ 2
      ∂(HilbertStepEnergy.timeMeasure.prod μ)) =
      ∫ t, (∫ ω, ‖HilbertStepEnergy.field I a b X t ω‖ ^ 2 ∂μ)
        ∂HilbertStepEnergy.timeMeasure :=
  integral_prod _ (integrable_norm_field_sq I a b X hX)

end PAM.HilbertStepLp
