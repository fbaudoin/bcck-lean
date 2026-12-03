module

public import PAM.HilbertStepEnergy
public import Mathlib.Probability.Process.Predictable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Predictable Hilbert-valued product L²

The target consists of product-a.e. classes admitting strongly predictable
representatives. This definition does not assert elementary predictable density.
-/

@[expose] public section

open MeasureTheory
open scoped Topology NNReal

noncomputable section

namespace PAM.PredictableHilbertLp

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predictable measurability is subordinate to ambient product measurability,
including the time-zero generators. No usual-conditions assumption is used. -/
theorem predictable_le (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    exact (measurableSet_singleton _).prod (𝓕.le _ _ hA)
  · intro t A hA
    exact measurableSet_Ioi.prod (𝓕.le _ _ hA)

/-- Hilbert-valued L² classes with a strongly predictable representative. The
measure is ambient product measure, not a measure on separately chosen sections. -/
abbrev Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (μ : Measure Ω) :=
  lpMeas E ℝ 𝓕.predictable 2 (HilbertStepEnergy.timeMeasure.prod μ)

/-- This a.e. predictable subspace is complete without spatial separability. -/
instance spaceComplete [CompleteSpace E]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (μ : Measure Ω) :
    CompleteSpace (Space E 𝓕 μ) := by
  have : Fact (𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω))) := ⟨predictable_le 𝓕⟩
  exact inferInstance

/-- The predictable subspace is closed in ambient product L². -/
theorem isClosed_space [CompleteSpace E]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (μ : Measure Ω) :
    IsClosed (lpMeas E ℝ 𝓕.predictable 2 (HilbertStepEnergy.timeMeasure.prod μ) :
      Set (Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ))) :=
  isClosed_aestronglyMeasurable (predictable_le 𝓕)

/-- Each predictable L² class admits an actual H-valued strongly predictable
representative. This does not construct a vertexwise physical representative. -/
theorem exists_representative (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (μ : Measure Ω) (f : Space E 𝓕 μ) :
    ∃ u : ℝ≥0 → Ω → E, IsStronglyPredictable 𝓕 u ∧
      (fun p : ℝ≥0 × Ω ↦ u p.1 p.2) =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
        (f : Lp E 2 (HilbertStepEnergy.timeMeasure.prod μ)) := by
  obtain ⟨g, hg, heq⟩ := lpMeas.aestronglyMeasurable f
  exact ⟨Function.curry g, hg, heq.symm⟩

end PAM.PredictableHilbertLp
