module

public import BCCK.SourceCaloricHarnack
public import BCCK.SourceCaloricHolder

/-! # The Harnack implication under the paper's original standing hypotheses -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace BCCK.SourceStandingCaloricHarnack
open SourceDirichletFormContract

variable {X Ω V : Type*} [MetricSpace X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (μ : Measure X) (o : X) (dh dw cV CV : ℝ) (hdh : 0 < dh) (hw : 2 ≤ dw)
  (hcV : 0 < cV)
  (hlo : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
  (hhi : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y, c * t ^ (-dh / dw) *
    Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-dh / dw) *
    Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (ha : Adapted d.filtration d.path)
  (hStrong : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)
  (hPaths : ∀ x, ∀ᵐ ω ∂d.law x, Continuous (fun t ↦ d.path t ω))
  (j : V →L[ℝ] Lp ℝ 2 μ) (hDir : Dirichlet μ j) (hReg : Regular μ j) (hLoc : StronglyLocal μ j)
  (hAssoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)

include hdh hw hp hc hC hl hu s d ha hStrong hPaths hAssoc in
/-- Ahlfors regularity and the actual two-sided sub-Gaussian estimates
give the original locally weak parabolic Harnack inequality. -/
theorem source :
    let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hlo hhi
    let : SecondCountableTopology X := AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hlo hhi
    let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hlo
    let cal := OriginalWeakCaloricFamily.family μ j hReg hDir.markov hLoc
    ∃ H : ParabolicHarnackCylinders.Parameters, ParabolicHarnackCylinders.WeakHarnack μ cal H dw := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hlo hhi
  let : SecondCountableTopology X := AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hlo hhi
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hlo
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hhi
  let : ∀ x, IsProbabilityMeasure (d.law x) := d.probability
  let r := dh/dw
  have hdw : 1 < dw := by linarith
  have hr : 0 ≤ r := div_nonneg hdh.le (by linarith)
  have hdim : dw*r = dh := by dsimp [r]; field_simp
  have k := SourceHeatKernelProperties.of_source_components μ o dh dw cV CV hcV hlo hhi
    p hp c C hc hC hl hu s d
  have hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y := by
    intro t ht x y
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht] using k.nonneg t ht x y
  have hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1 := by
    intro t ht x
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht] using k.mass t ht x
  have hsym : ∀ t > 0, ∀ x y, p t x y = p t y x := by
    intro t ht x y
    simpa only [PositiveTimeHeat.zeroExtend_of_pos p ht] using k.symmetric t x y
  have hUpper := SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le
    (by simpa only [r,neg_div] using hu)
  exact SourceCaloricHarnack.exists_parameters μ p d.law d.filtration d.path ha hStrong hPaths r dw c C
    hdw hc hC d.density (by simpa only [r,neg_div] using hl) (by simpa only [r,neg_div] using hu)
    hp hsym s hr hn hm hUpper j hDir hReg hLoc hAssoc dh cV CV hcV hlo hhi hdim
    (one_le_two.trans hw)

end BCCK.SourceStandingCaloricHarnack
