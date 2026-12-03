module

public import BCCK.SourceHeatFromSemigroup
public import BCCK.SourceHeatHunt

/-! # Proper association of the constructed all-start Hunt laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace BCCK.SourceHeatHuntExistence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Data for continuous probability laws properly associated with the given
operators and with the usual strong Markov property. -/
structure Realization (μ : Measure X) (p : ℝ → X → X → ℝ)
    (s : SourceHeatKernelProperties.SemigroupData μ p) where
  transitions : SourceHeatKernelProperties.TransitionData μ p C(ℝ≥0, X)
  measurable_law : Measurable transitions.law
  state_eq : ∀ u a, transitions.path u a = a u
  starts_at : ∀ x, ∀ᵐ a ∂transitions.law x, transitions.path 0 a = x
  proper_association : ∀ u > 0, ∀ f : Lp ℝ 2 μ,
    Continuous (fun x ↦ ∫ a, f (transitions.path u a) ∂transitions.law x) ∧
    (s.operator u f : X → ℝ) =ᵐ[μ]
      (fun x ↦ ∫ a, f (transitions.path u a) ∂transitions.law x)
  usual : ∀ x, Filtration ℝ≥0
    (inferInstance : MeasurableSpace (NullMeasurableSpace C(ℝ≥0, X) (transitions.law x)))
  usual_complete : ∀ x, (usual x).IsComplete (transitions.law x).completion
  usual_rightContinuous : ∀ x, (usual x).IsRightContinuous
  conditional : ∀ x (τ : NullMeasurableSpace C(ℝ≥0, X) (transitions.law x) → WithTop ℝ≥0)
    (hτ : IsStoppingTime (usual x) τ) (u : ℝ≥0)
    (f : X → ℝ), Measurable f → ∀ M : ℝ, (∀ y, ‖f y‖ ≤ M) →
    let F := {a | τ a ≠ ⊤}
    let B t a := transitions.path t (PAM.ProbabilityCompletion.forget (transitions.law x) a)
    let L a := f (B ((τ a).untopA + u) a)
    let R a := ∫ b, f (transitions.path u b) ∂transitions.law (B (τ a).untopA a)
    Integrable (F.indicator L) (transitions.law x).completion ∧
      ((transitions.law x).completion)[F.indicator L | hτ.measurableSpace]
        =ᵐ[(transitions.law x).completion] F.indicator R
  quasiLeftContinuous : ∀ x
    (τ : ℕ → NullMeasurableSpace C(ℝ≥0, X) (transitions.law x) → WithTop ℝ≥0)
    (u : NullMeasurableSpace C(ℝ≥0, X) (transitions.law x) → ℝ≥0)
    (a : NullMeasurableSpace C(ℝ≥0, X) (transitions.law x)),
    Tendsto (fun n ↦ τ n a) atTop (𝓝 (u a : WithTop ℝ≥0)) →
    Tendsto (fun n ↦ transitions.path (τ n a).untopA
      (PAM.ProbabilityCompletion.forget (transitions.law x) a)) atTop
      (𝓝 (transitions.path (u a) (PAM.ProbabilityCompletion.forget (transitions.law x) a)))

variable [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (p₀ : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p₀)
  (hp₀ : ContinuousOn (fun q : ℝ × (X × X) ↦ p₀ q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t^(-r) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p₀ t x y)
  (hu : ∀ t > 0, ∀ x y, p₀ t x y ≤ C * t^(-r) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (same : ∀ t > 0, ∀ x y, p₀ t x y = p t x y)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (s₀ : SourceHeatKernelProperties.SemigroupData μ p₀)
  (same_operators : s₀.operator = s.operator)

local notation "D" => SourceHeatStrongMarkov.transitionData μ p₀ k hp₀ r dw c C hdw hc hC hl hu

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Positive-time equality of the two representatives retains the original
operator and density in the constructed Hunt laws. -/
def realize : Realization μ p s where
  transitions :=
    { law := (D).law
      probability := (D).probability
      path := (D).path
      measurable_path := (D).measurable_path
      filtration := (D).filtration
      density := fun t ht x A hA ↦ by
        simpa only [same t (NNReal.coe_pos.mpr ht)] using (D).density t ht x A hA
      strong := fun x ↦ by
        intro τ hτ u hu0 A hA
        simpa only [same u (NNReal.coe_pos.mpr hu0)] using (D).strong x τ hτ u hu0 A hA }
  measurable_law := SourceHeatPathLaw.measurable_pathLaw μ p₀ k hp₀ r dw c C hdw hc hC hl hu
  state_eq := fun _ _ ↦ rfl
  starts_at := SourceHeatStrongMarkov.starts_at μ p₀ k hp₀ r dw c C hdw hc hC hl hu
  proper_association := fun u hu0 f ↦ by
    rw [← same_operators]
    exact SourceHeatHunt.proper_association μ p₀ k hp₀ r dw c C hdw hc hC hl hu s₀ u hu0 f
  usual := SourceHeatHunt.usual μ p₀ k hp₀ r dw c C hdw hc hC hl hu
  usual_complete := SourceHeatHunt.usual_complete μ p₀ k hp₀ r dw c C hdw hc hC hl hu
  usual_rightContinuous := SourceHeatHunt.usual_rightContinuous μ p₀ k hp₀ r dw c C hdw hc hC hl hu
  conditional := SourceHeatHunt.conditional μ p₀ k hp₀ r dw c C hdw hc hC hl hu
  quasiLeftContinuous := SourceHeatHunt.quasiLeftContinuous μ p₀ k hp₀ r dw c C hdw hc hC hl hu

end BCCK.SourceHeatHuntExistence

namespace BCCK.SourceHeatFromSemigroup

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
  (hlower : ∀ x : X, ∀ R : ℝ, 0 < R →
    ENNReal.ofReal (cμ * R ^ dh) ≤ μ (Metric.ball x R))
  (hupper : ∀ x : X, ∀ R : ℝ, 0 < R →
    μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ * R ^ dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t ^ (-dh / dw) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-dh / dw) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hm : ∀ t > 0, (fun x ↦ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ] fun _ ↦ 1)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

include o hcμ hlower hupper hp hdw hc hC hl hu hm s in
/-- The original conservative semigroup has a properly associated
continuous Hunt realization for every starting point. -/
theorem exists_hunt :
    Nonempty (SourceHeatHuntExistence.Realization μ p s) := by
  have : Nonempty X := ⟨o⟩
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ hupper
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
  have : PolishSpace X := inferInstance
  have : StandardBorelSpace X := inferInstance
  let p₀ := PositiveTimeHeat.zeroExtend p
  let k := properties μ o dh dw cμ Cμ hcμ hlower hupper p hp c C hdw hc hC hl hu hm s
  have hl' : ∀ t > 0, ∀ x y, c * t ^ (-(dh / dw)) *
      Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p₀ t x y := by
    intro t ht
    simpa only [p₀, neg_div, PositiveTimeHeat.zeroExtend_of_pos _ ht] using hl t ht
  have hu' : ∀ t > 0, ∀ x y, p₀ t x y ≤ C * t ^ (-(dh / dw)) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) := by
    intro t ht
    simpa only [p₀, neg_div, PositiveTimeHeat.zeroExtend_of_pos _ ht] using hu t ht
  exact ⟨SourceHeatHuntExistence.realize μ p p₀ k
    (zeroExtend_continuous p hp) (dh / dw) dw c C hdw hc hC hl' hu'
    (fun _ ht ↦ PositiveTimeHeat.zeroExtend_of_pos p ht) s (zeroExtendSemigroup μ p s) rfl⟩

end BCCK.SourceHeatFromSemigroup
