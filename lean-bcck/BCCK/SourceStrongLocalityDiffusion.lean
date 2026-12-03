module
public import BCCK.OriginalRightContinuousPathLaw
public import BCCK.SourceHeatFromSemigroup
public import BCCK.StrongLocalHeatDiffusion

/-! # Strong locality on the unchanged form implies continuous original Hunt paths -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal InnerProductSpace
noncomputable section

namespace BCCK.SourceStrongLocalityDiffusion

variable {X Ω V : Type*} [MetricSpace X] [LocallyCompactSpace X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hdh : 0 < dh) (hcμ : 0 < cμ)
  (hlμ : ∀ x : X, ∀ R > (0 : ℝ), ENNReal.ofReal (cμ*R^dh) ≤ μ (Metric.ball x R))
  (huμ : ∀ x : X, ∀ R > (0 : ℝ), μ (Metric.ball x R) ≤ ENNReal.ofReal (Cμ*R^dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (c C : ℝ) (hdw : 2 ≤ dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t ^ (-dh / dw) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-dh / dw) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hm : ∀ t > 0, (fun x ↦ ∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) =ᵐ[μ] fun _ ↦ 1)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (ha : Adapted d.filtration d.path)
  (hjpath : Measurable (Function.uncurry d.path))
  (hstrong : StrongMarkovStateProperty.FiniteStoppingConditional d.law d.filtration d.path)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : SourceDirichletFormContract.Dirichlet μ j)
  (hreg : SourceDirichletFormContract.Regular μ j)
  (hlocal : SourceDirichletFormContract.StronglyLocal μ j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)

local notation "p⁺" => PositiveTimeHeat.zeroExtend p

omit [MetricSpace X] [LocallyCompactSpace X] [CompleteSpace X] [BorelSpace X] in
private def positiveData : SourceHeatKernelProperties.TransitionData μ p⁺ Ω where
  law := d.law
  probability := d.probability
  path := d.path
  measurable_path := d.measurable_path
  filtration := d.filtration
  density t ht x A hA := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (NNReal.coe_pos.mpr ht)] using
      d.density t ht x A hA
  strong x τ hτ t ht A hA := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p (NNReal.coe_pos.mpr ht)] using
      d.strong x τ hτ t ht A hA

include o hdh hcμ hlμ huμ hp hdw hc hC hl hu hm s ha hjpath hstrong j hDir hreg hlocal hassoc in
omit [CompleteSpace X] in
/-- The original Hunt process becomes continuous under each starting law.
The input is càdlàg, with the actual transition and original weak generator graph. -/
theorem source_ae_continuous (x : X)
    (hcad : ∀ᵐ ω ∂d.law x, (∀ t, ContinuousWithinAt (fun a ↦ d.path a ω) (Ici t) t) ∧
      ∀ t, ∃ z, Tendsto (fun a ↦ d.path a ω) (𝓝[<] t) (𝓝 z)) :
    ∀ᵐ ω ∂d.law x, Continuous (fun t ↦ d.path t ω) := by
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlμ huμ
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ huμ
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cμ hcμ hlμ
  let : ∀ y, IsProbabilityMeasure (d.law y) := d.probability
  have hdw' : 1 < dw := by linarith
  let k := SourceHeatFromSemigroup.properties μ o dh dw cμ Cμ hcμ hlμ huμ p hp c C
    hdw' hc hC hl hu hm s
  have hUpper : ∀ t > 0, ∀ x y, p⁺ t x y ≤ C*t^(-(dh/dw)) := by
    intro t ht y z
    rw [PositiveTimeHeat.zeroExtend_of_pos p ht]
    exact SubGaussianKernelBounds.uniform_upper p (dh/dw) dw c C hc.le hC.le
      (by simpa only [neg_div] using hu) t ht y z
  exact StrongLocalHeatDiffusion.ae_continuous μ p⁺ k (positiveData μ p d)
    (SourceHeatFromSemigroup.zeroExtendSemigroup μ p s) ha
    (StrongMarkovStateProperty.finiteStoppingState_of_joint d.law d.filtration d.path hjpath hstrong)
    (SourceHeatFromSemigroup.zeroExtend_continuous p hp) (dh/dw) C
    (div_nonneg hdh.le (by linarith)) hC.le hUpper
    j hDir hreg hlocal hassoc x hcad

include o hcμ hlμ huμ hp hdw hc hC hl hu hm s ha in
omit [LocallyCompactSpace X] in
/-- A right-continuous original process has a continuous read on one common
event and its pushforward equals the all-start law of the given heat density. -/
theorem source_right_continuous_law (x : X)
    (hstart : ∀ᵐ ω ∂d.law x, d.path 0 ω = x)
    (hR : ∀ᵐ ω ∂d.law x, ∀ t, ContinuousWithinAt (fun a ↦ d.path a ω) (Ici t) t) :
    let : Nonempty X := ⟨o⟩
    let : SecondCountableTopology X :=
      AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlμ huμ
    let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ huμ
    let : PolishSpace X := inferInstance
    let : StandardBorelSpace X := inferInstance
    let hdw' : 1 < dw := by linarith
    let k := SourceHeatFromSemigroup.properties μ o dh dw cμ Cμ hcμ hlμ huμ p hp c C
      hdw' hc hC hl hu hm s
    let hl' : ∀ t > 0, ∀ x y, c * t ^ (-(dh / dw)) *
      Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p⁺ t x y := by
        intro t ht y z
        simpa only [neg_div, PositiveTimeHeat.zeroExtend_of_pos p ht] using hl t ht y z
    let hu' : ∀ t > 0, ∀ x y, p⁺ t x y ≤ C * t ^ (-(dh / dw)) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) := by
        intro t ht y z
        simpa only [neg_div, PositiveTimeHeat.zeroExtend_of_pos p ht] using hu t ht y z
    ∃ read : Ω → C(ℝ≥0, X), Measurable read ∧
      (∀ᵐ ω ∂d.law x, ∀ t, read ω t = d.path t ω) ∧
      (d.law x).map read = SourceHeatPathLaw.law μ p⁺ k
        (SourceHeatFromSemigroup.zeroExtend_continuous p hp) (dh/dw) dw c C hdw' hc hC hl' hu' x := by
  let : Nonempty X := ⟨o⟩
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlμ huμ
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ huμ
  let : PolishSpace X := inferInstance
  let : StandardBorelSpace X := inferInstance
  dsimp only
  exact OriginalRightContinuousPathLaw.given_path_law μ p⁺ _ (positiveData μ p d) ha
    (SourceHeatFromSemigroup.zeroExtend_continuous p hp) (dh/dw) dw c C
    (by linarith) hc hC _ _ x hstart hR

end BCCK.SourceStrongLocalityDiffusion
