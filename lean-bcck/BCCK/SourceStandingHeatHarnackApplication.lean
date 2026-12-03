module

public import BCCK.SourceStandingCaloricHarnack
public import BCCK.HeatSemigroupCaloricHolder
public import BCCK.SourceHeatFromSemigroup

/-! # The source parabolic Harnack route to weak Bakry–Émery -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace BCCK.SourceStandingHeatHarnackApplication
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

include o hdh hw hcV hlo hhi hp hc hC hl hu s d ha hStrong hPaths j hDir hReg hLoc hAssoc in
/-- The actual caloric regularity argument applies to the unchanged heat
semigroup and yields its weak Bakry–Émery estimate on original L∞. -/
theorem source :
    ∃ η A : ℝ, 0 < η ∧ η < 1 ∧ 0 < A ∧ HeatSpatialSmoothing.WeakBakryEmery μ p η dw A := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh cV CV hcV hlo hhi
  let : SecondCountableTopology X := AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hlo hhi
  let : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cV hcV hlo
  let : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hhi
  obtain ⟨H,hH⟩ := SourceStandingCaloricHarnack.source μ o dh dw cV CV hdh hw hcV hlo hhi
    p hp c C hc hC hl hu s d ha hStrong hPaths j hDir hReg hLoc hAssoc
  let q := PositiveTimeHeat.zeroExtend p
  let r := dh/dw
  have k := SourceHeatKernelProperties.of_source_components μ o dh dw cV CV hcV hlo hhi
    p hp c C hc hC hl hu s d
  have hUpper : ∀ t > 0, ∀ x y, q t x y ≤ C*t^(-r) := by
    intro t ht x y
    rw [show q t x y = p t x y from PositiveTimeHeat.zeroExtend_of_pos p ht x y]
    exact SubGaussianKernelBounds.uniform_upper p r dw c C hc.le hC.le
      (by simpa only [r,neg_div] using hu) t ht x y
  have hq := SourceHeatFromSemigroup.zeroExtend_continuous p hp
  let sq := SourceHeatFromSemigroup.zeroExtendSemigroup μ p s
  have hsq : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ sq.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a :=
    hAssoc
  obtain ⟨η,A,hη,hη₁,hA,hW⟩ := HeatSemigroupCaloricHolder.source_bound μ q k hq r C hUpper
    sq j hReg hDir.markov hLoc hsq dw (one_le_two.trans hw) H hH o
    (fun R hR ↦ (hhi o R hR).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨η,A,hη,hη₁,hA,?_⟩
  intro t ht f hf x y
  have h := hW t ht f hf x y
  simpa only [HeatSpatialSmoothing.average,q,PositiveTimeHeat.zeroExtend_of_pos p ht] using h

end BCCK.SourceStandingHeatHarnackApplication
