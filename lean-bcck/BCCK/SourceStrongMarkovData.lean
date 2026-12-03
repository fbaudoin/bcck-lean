module

public import BCCK.StrongMarkovStateProperty
public import BCCK.SourceHeatKernelProperties

/-! # Original source process components from standard state-observable SMP

The input strong Markov property is the actual starting-law state-observable
identity. The density stopping-time component in the existing source record is
derived by event indicators and the literal original transition law. The
original laws, process, filtration and kernel are retained. This does not
construct a Hunt process or a Dirichlet form.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace BCCK.SourceStrongMarkovData
variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

/-- Construct the existing original-source process record from genuine standard state SMP. -/
def transitionData (μ : Measure X) (p : ℝ → X → X → ℝ)
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hB : ∀ t, Measurable (B t))
    (htransition : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ A : Set X, MeasurableSet A →
      (P x).real (B t ⁻¹' A) = ∫ y in A, p t x y ∂μ)
    (hstrong : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) :
    SourceHeatKernelProperties.TransitionData μ p Ω where
  law := P
  probability x := inferInstanceAs (IsProbabilityMeasure (P x))
  path := B
  measurable_path := hB
  filtration := ℱ
  density := htransition
  strong := StrongMarkovStateProperty.finiteStoppingDensity_of_state μ P ℱ B hB
    (fun t : ℝ≥0 ↦ p t) htransition hstrong

/-- The literal standard conditional state formula and actual joint process also construct the source record. -/
def transitionData_of_joint (μ : Measure X) (p : ℝ → X → X → ℝ)
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hB : Measurable (Function.uncurry B))
    (htransition : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ A : Set X, MeasurableSet A →
      (P x).real (B t ⁻¹' A) = ∫ y in A, p t x y ∂μ)
    (hstrong : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B) :
    SourceHeatKernelProperties.TransitionData μ p Ω :=
  transitionData μ p P ℱ B (fun _t ↦ hB.comp measurable_prodMk_left) htransition
    (StrongMarkovStateProperty.finiteStoppingState_of_joint P ℱ B hB hstrong)

end BCCK.SourceStrongMarkovData
