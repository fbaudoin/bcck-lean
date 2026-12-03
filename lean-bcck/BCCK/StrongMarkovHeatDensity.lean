module

public import BCCK.HeatMarkovChapman
public import Mathlib.Probability.Process.Stopping

/-! # The finite stopping-time density component of the strong Markov property

The property below is an explicit conditional-expectation statement at every
finite-valued stopping time, with the actual stopping-time sigma algebra. It is
the indicator-density component of the usual strong Markov assumption, not a
definition of a Hunt process or a claim that such a process exists. Applying it
to constant stopping times discharges the conditional premise of the all-point
CK bridge. No right-continuity or additional usual conditions are imposed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.StrongMarkovHeatDensity

variable {X Ω : Type*} [MeasurableSpace X] [mΩ : MeasurableSpace Ω]

/-- The indicator-density strong Markov identity at every finite-valued stopping time. -/
def FiniteStoppingDensity (μ : Measure X) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (p : ℝ≥0 → X → X → ℝ) : Prop :=
  ∀ τ : Ω → ℝ≥0,
    ∀ hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)),
    ∀ t : ℝ≥0, 0 < t → ∀ A : Set X, MeasurableSet A →
      (P[(fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (B (τ ω + t) ω)) |
        hτ.measurableSpace]) =ᵐ[P]
          (fun ω ↦ ∫ y in A, p t (B (τ ω) ω) y ∂μ)

/-- Constant stopping times give the actual deterministic-time conditional Markov identity. -/
theorem deterministic (μ : Measure X) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (p : ℝ≥0 → X → X → ℝ)
    (hstrong : FiniteStoppingDensity μ P ℱ B p)
    (s t : ℝ≥0) (ht : 0 < t) (A : Set X) (hA : MeasurableSet A) :
    (P[(fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (B (s + t) ω)) | ℱ s]) =ᵐ[P]
      (fun ω ↦ ∫ y in A, p t (B s ω) y ∂μ) := by
  simpa only [IsStoppingTime.measurableSpace_const] using
    hstrong (fun _ ↦ s) (isStoppingTime_const ℱ s) t ht A hA

end BCCK.StrongMarkovHeatDensity

namespace BCCK.StrongMarkovHeatDensity

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- Actual transition laws and finite stopping-time Markov density imply all-point heat CK. -/
theorem chapmanKolmogorov (μ : Measure X) [SFinite μ] [Measure.IsOpenPosMeasure μ]
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
    (hB : ∀ t, Measurable[mΩ] (B t)) (p : ℝ≥0 → X → X → ℝ)
    (hp : ∀ t > 0, Measurable (Function.uncurry (p t)))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hc : ∀ t > 0, Continuous (Function.uncurry (p t)))
    (hu : ∀ t > 0, ∃ C : ℝ, ∀ x y, ‖p t x y‖ ≤ C)
    (htransition : ∀ t > 0, ∀ x, ∀ A : Set X, MeasurableSet A →
      (P x).real (B t ⁻¹' A) = ∫ y in A, p t x y ∂μ)
    (hstrong : ∀ x, FiniteStoppingDensity μ (P x) ℱ B p) :
    ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y := by
  intro s hs t ht x
  obtain ⟨C, hC⟩ := hu t ht
  exact HeatMarkovChapman.chapmanKolmogorov μ P (ℱ s) (ℱ.le s) x
    (B s) (B t) (B (s + t)) (hB s) (hB (s + t))
    (p s) (p t) (p (s + t)) (hp s hs) (hp t ht) (hp (s + t) (add_pos hs ht))
    (hn s hs) (hn t ht) (hn (s + t) (add_pos hs ht))
    (hc t ht) (hc (s + t) (add_pos hs ht)) C hC
    (htransition s hs x) (htransition t ht) (htransition (s + t) (add_pos hs ht) x)
    (fun A hA ↦ deterministic μ (P x) ℱ B p (hstrong x) s t ht A hA)

end BCCK.StrongMarkovHeatDensity
