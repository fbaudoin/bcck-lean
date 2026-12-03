module

public import BCCK.StrongMarkovHeatDensity
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! # Standard state-observable strong Markov interpretation

The property is stated for actual starting laws and actual state observables,
with Mathlib's stopping-time sigma algebra and conditional expectation. The
stopped observable is explicitly integrable. Testing this standard property
against event indicators derives the source density component; no density
Markov premise or Hunt-process existence assertion is supplied.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.StrongMarkovStateProperty
variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

/-- The standard strong Markov state-observable property at every everywhere-finite stopping time.
The stopping time may have infinite range; only its values are finite. -/
def FiniteStoppingState (P : X → Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → X) : Prop :=
  ∀ x : X, ∀ τ : Ω → ℝ≥0,
    ∀ hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)),
    ∀ t : ℝ≥0, 0 < t → ∀ f : X → ℝ, Measurable f →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) →
      Integrable (fun ω ↦ f (B (τ ω + t) ω)) (P x) ∧
        (P x)[(fun ω ↦ f (B (τ ω + t) ω)) | hτ.measurableSpace] =ᵐ[P x]
          (fun ω ↦ ∫ η, f (B t η) ∂P (B (τ ω) ω))

/-- The actual expectation of a state-event indicator is its probability under the original law. -/
theorem indicator_expectation (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → X)
    (hY : Measurable Y) (A : Set X) (hA : MeasurableSet A) :
    (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P) = P.real (Y ⁻¹' A) := by
  have he : (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) =
      (Y ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : Y ω ∈ A <;> simp [hω]
  rw [he, integral_indicator_const _ (hY hA)]
  simp only [smul_eq_mul, mul_one]

/-- Testing the genuine state-observable property against `1_A` derives the literal density contract. -/
theorem finiteStoppingDensity_of_state (μ : Measure X) (P : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hB : ∀ t, Measurable (B t)) (p : ℝ≥0 → X → X → ℝ)
    (htransition : ∀ t > 0, ∀ x, ∀ A : Set X, MeasurableSet A →
      (P x).real (B t ⁻¹' A) = ∫ y in A, p t x y ∂μ)
    (hstrong : FiniteStoppingState P ℱ B) :
    ∀ x, StrongMarkovHeatDensity.FiniteStoppingDensity μ (P x) ℱ B p := by
  intro x τ hτ t ht A hA
  have hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : X, ‖A.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ C := by
    refine ⟨1, by norm_num, ?_⟩
    intro y
    by_cases hy : y ∈ A <;> simp [hy]
  have he := (hstrong x τ hτ t ht (A.indicator (fun _ ↦ (1 : ℝ)))
    (measurable_const.indicator hA) hb).2
  refine he.trans ?_
  exact Eventually.of_forall (fun ω ↦
    (indicator_expectation (P (B (τ ω) ω)) (B t) (hB t) A hA).trans
      (htransition t ht (B (τ ω) ω) A hA))

/-- The literal conditional state identity in the usual strong Markov statement. -/
def FiniteStoppingConditional (P : X → Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → X) : Prop :=
  ∀ x : X, ∀ τ : Ω → ℝ≥0,
    ∀ hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)),
    ∀ t : ℝ≥0, 0 < t → ∀ f : X → ℝ, Measurable f →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) →
        (P x)[(fun ω ↦ f (B (τ ω + t) ω)) | hτ.measurableSpace] =ᵐ[P x]
          (fun ω ↦ ∫ η, f (B t η) ∂P (B (τ ω) ω))

/-- Everywhere-finite stopping times are measurable for their actual stopping-time sigma algebra. -/
theorem measurable_finite_stopping (ℱ : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] τ := by
  simpa only [WithTop.untopD_coe] using hτ.measurable.untopD (0 : ℝ≥0)

/-- Actual joint process measurability and boundedness give genuine stopped-observable integrability. -/
theorem integrable_stopped_observable (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hB : Measurable (Function.uncurry B)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (t : ℝ≥0) (f : X → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C) :
    Integrable (fun ω ↦ f (B (τ ω + t) ω)) P := by
  have hτm : Measurable τ :=
    (measurable_finite_stopping ℱ τ hτ).mono hτ.measurableSpace_le le_rfl
  have hg : Measurable (fun ω ↦ f (B (τ ω + t) ω)) :=
    hf.comp (hB.comp ((hτm.add measurable_const).prodMk measurable_id))
  obtain ⟨C, _hC, hb⟩ := hb
  exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall (fun ω ↦ hb _))

/-- With the source's jointly measurable process, the usual state CE statement is a genuine integrable SMP. -/
theorem finiteStoppingState_of_joint (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hB : Measurable (Function.uncurry B)) (hstrong : FiniteStoppingConditional P ℱ B) :
    FiniteStoppingState P ℱ B := by
  intro x τ hτ t ht f hf hb
  exact ⟨integrable_stopped_observable (P x) ℱ B hB τ hτ t f hf hb,
    hstrong x τ hτ t ht f hf hb⟩

/-- Removing the explicit integrability witness recovers exactly the usual conditional state formula. -/
theorem finiteStoppingConditional_of_state (P : X → Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hstrong : FiniteStoppingState P ℱ B) :
    FiniteStoppingConditional P ℱ B := by
  intro x τ hτ t ht f hf hb
  exact (hstrong x τ hτ t ht f hf hb).2

/-- Under actual joint process measurability, the genuine and usual CE-only state formulations coincide. -/
theorem state_iff_conditional_of_joint (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hB : Measurable (Function.uncurry B)) :
    FiniteStoppingState P ℱ B ↔ FiniteStoppingConditional P ℱ B :=
  ⟨finiteStoppingConditional_of_state P ℱ B, finiteStoppingState_of_joint P ℱ B hB⟩

section ContinuousPaths
variable [TopologicalSpace X] [PseudoMetrizableSpace X] [BorelSpace X]

/-- In an actual continuous-path model, deterministic section measurability gives joint process measurability. -/
theorem measurable_process_of_continuous_paths (B : ℝ≥0 → Ω → X)
    (hB : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω)) :
    Measurable (Function.uncurry B) :=
  measurable_uncurry_of_continuous_of_measurable hc hB

/-- Standard state SMP in a continuous-path model yields genuine stopped-observable SMP. -/
theorem finiteStoppingState_of_continuous_paths (P : X → Measure Ω)
    [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hB : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous (fun t ↦ B t ω))
    (hstrong : FiniteStoppingConditional P ℱ B) : FiniteStoppingState P ℱ B :=
  finiteStoppingState_of_joint P ℱ B (measurable_process_of_continuous_paths B hB hc) hstrong

end ContinuousPaths

end BCCK.StrongMarkovStateProperty
