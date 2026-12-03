module
public import BCCK.SourcePositiveTimeRepresentations
public import BCCK.SourceHeatGeneratorIdentification
public import BCCK.SourcePositiveTimePolarHit

/-! # Hunt association and capacity from the paper's positive-time data -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourceHuntCapacity

/-- The given Hunt laws represent the original semigroup continuously on
positive times. They avoid sets of the original form capacity zero from every
starting point at strictly positive times. -/
theorem associated_and_avoids
    {X Ω V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) (o : X) (dh dw cV CV : ℝ) (hcV : 0 < cV)
    (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV * R^dh) ≤ μ (Metric.ball x R))
    (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV * R^dh))
    (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ t > 0, ∀ x y, c * t ^ (-dh/dw) *
      Real.exp (-(C * (dist x y ^ dw/t)^(1/(dw-1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-dh/dw) *
      Real.exp (-(c * (dist x y ^ dw/t)^(1/(dw-1)))))
    (s : SourceHeatKernelProperties.SemigroupData μ p)
    (d : SourceHeatKernelProperties.TransitionData μ p Ω)
    (hadapt : Adapted d.filtration d.path)
    (hmarkov : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)
    (hpath : ∀ x, ∀ᵐ ω ∂d.law x, Continuous (fun t : ℝ≥0 ↦ d.path t ω))
    (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
    (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a) :
    (∀ t : ℝ≥0, 0 < t → ∀ f : Lp ℝ 2 μ,
      Continuous (fun x ↦ ∫ ω, f (d.path t ω) ∂d.law x) ∧
      (s.operator t f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ ω, f (d.path t ω) ∂d.law x)) ∧
    (∀ x (A : Set X), FormCapacity.capacity μ j A = 0 →
      (d.law x) {ω | ∃ t > (0 : ℝ≥0), d.path t ω ∈ A} = 0) := by
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hvolL hvolU
  let p₀ := PositiveTimeHeat.zeroExtend p
  let s₀ := SourceHeatGeneratorIdentification.zeroExtendData μ p s
  let d₀ := SourcePositiveTimeRepresentations.transition μ p d
  have heat := SourceHeatKernelProperties.of_source_components μ o dh dw cV CV hcV
    hvolL hvolU p hp c C hc hC hlower hupper s d
  have hp₀ : ContinuousOn (fun q : ℝ × (X × X) ↦ p₀ q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
    apply hp.congr
    intro q hq
    exact PositiveTimeHeat.zeroExtend_of_pos p hq q.2.1 q.2.2
  have hu : ∀ t > 0, ∀ x y, p₀ t x y ≤ C * t ^ (-(dh/dw)) := by
    intro t ht x y
    rw [show p₀ t x y = p t x y from PositiveTimeHeat.zeroExtend_of_pos p ht x y]
    exact SubGaussianKernelBounds.uniform_upper p (dh/dw) dw c C hc.le hC.le
      (by simpa only [neg_div] using hupper) t ht x y
  refine ⟨?_, ?_⟩
  · intro t ht f
    exact SourceHuntProperAssociation.proper_association μ p₀ heat d₀ s₀ hp₀ t ht f
  · intro x A hA
    exact SourcePositiveTimePolarHit.zero_positive_hit μ p₀ heat d₀ hadapt hmarkov
      hpath hp₀ (dh/dw) C hu s₀ j hj hassoc x A hA

end BCCK.SourceHuntCapacity
