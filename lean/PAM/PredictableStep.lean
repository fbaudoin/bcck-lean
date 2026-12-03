module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Elementary predictable processes

A coefficient measurable at time `a`, multiplied by the time indicator of `(a,b]`,
is predictable for the actual Mathlib predictable σ-algebra. Finite sums retain
predictability. Coefficients need not be bounded. This process construction does
not construct the completed stochastic integral or prove density in its norm.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

namespace PAM.PredictableStep

variable {Ω ι : Type*} {m : MeasurableSpace Ω}

/-- The elementary process with a left-endpoint coefficient and time support `(a,b]`. -/
noncomputable def step (a b : ℝ≥0) (H : Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ (Ioc a b).indicator (fun _ ↦ H ω) t

/-- Left-endpoint measurable coefficients give measurable elementary processes for
the predictable σ-algebra, with no boundedness or integrability requirement. -/
theorem measurable_step (𝓕 : Filtration ℝ≥0 m) (a b : ℝ≥0) (H : Ω → ℝ)
    (hH : Measurable[𝓕 a] H) :
    @Measurable (ℝ≥0 × Ω) ℝ 𝓕.predictable inferInstance
      (fun p ↦ step a b H p.1 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  apply measurable_of_Iio
  intro r
  have hrect := measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) a b
    (hH measurableSet_Iio : MeasurableSet[𝓕 a] (H ⁻¹' Iio r))
  have hslab := measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) a b
    (MeasurableSet.univ : MeasurableSet[𝓕 a] (univ : Set Ω))
  by_cases hr : 0 < r
  · convert hrect.union hslab.compl using 1
    ext p
    by_cases hp : p.1 ∈ Ioc a b <;> simp [step, hp, hr]
  · convert hrect using 1
    ext p
    by_cases hp : p.1 ∈ Ioc a b <;> simp [step, hp, hr]

/-- Elementary left-endpoint measurable processes are strongly predictable. -/
theorem stronglyPredictable_step (𝓕 : Filtration ℝ≥0 m) (a b : ℝ≥0) (H : Ω → ℝ)
    (hH : Measurable[𝓕 a] H) : IsStronglyPredictable 𝓕 (step a b H) :=
  (measurable_step 𝓕 a b H hH).stronglyMeasurable

/-- Arbitrary finite sums of elementary processes are strongly predictable.
Intervals may overlap, and the coefficient hypothesis is needed only on the finite set. -/
theorem stronglyPredictable_finset_sum (𝓕 : Filtration ℝ≥0 m) (F : Finset ι)
    (a b : ι → ℝ≥0) (H : ι → Ω → ℝ)
    (hH : ∀ i ∈ F, Measurable[𝓕 (a i)] (H i)) :
    IsStronglyPredictable 𝓕 (fun t ω ↦ ∑ i ∈ F, step (a i) (b i) (H i) t ω) := by
  exact Finset.stronglyMeasurable_fun_sum F
    (fun i hi ↦ stronglyPredictable_step 𝓕 (a i) (b i) (H i) (hH i hi))

end PAM.PredictableStep
