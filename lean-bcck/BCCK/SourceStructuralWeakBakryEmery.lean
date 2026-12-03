module
public import BCCK.StructuralWeakBakryEmery
public import BCCK.SourceStrongMarkovData

/-! Structural source wBE from the original given operator and starting-law components.
The analytic heat contract and topological measure requirements are derived. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceStructuralWeakBakryEmery
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]

/-- A structural exponent strictly between0 and1 satisfies literal source wBE for
EVERY original signed L∞ test. No additional regularity, caloric, PHI, killed
lower-bound, sigma-finiteness or second-countability conclusion is assumed. -/
theorem estimate (μ : Measure X) (o : X) (dh dw cV CV : ℝ) (hcV : 0 < cV) (hCV : 0 < CV)
    (hvolL : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cV*R^dh) ≤ μ (Metric.ball x R))
    (hvolU : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))
    (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ t > 0, ∀ x y, c*t^(-dh/dw)*
      Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
    (hupper : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-dh/dw)*
      Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
    (s : SourceHeatKernelProperties.SemigroupData μ p)
    (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hB : Measurable (Function.uncurry B))
    (hadapt : Adapted ℱ B)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingConditional P ℱ B)
    (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
      (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
    (hpath : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun t : ℝ≥0 ↦ B t ω))
    (hdh : 0 < dh) (hdw : 2 ≤ dw) :
    ∃ κ A : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < A ∧
      HeatSpatialSmoothing.WeakBakryEmery μ p κ dw A := by
  let : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hvolL hvolU
  let k := PositiveTimeHeat.zeroExtend p
  let d := SourceStrongMarkovData.transitionData_of_joint μ p P ℱ B hB hlaw hsmp
  have heat := SourceHeatKernelProperties.of_source_components μ o dh dw cV CV hcV
    hvolL hvolU p hp c C hc hC hlower hupper s d
  have hp0 : ContinuousOn (fun q : ℝ × (X × X) ↦ k q.1 q.2.1 q.2.2) {q | 0 < q.1} := by
    apply hp.congr
    intro q hq
    exact PositiveTimeHeat.zeroExtend_of_pos p hq q.2.1 q.2.2
  have hl0 : ∀ t > 0, ∀ x y, c*t^(-(dh/dw))*
      Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ k t x y := by
    intro t ht x y
    simpa only [k, PositiveTimeHeat.zeroExtend_of_pos p ht, neg_div] using hlower t ht x y
  have hu0 : ∀ t > 0, ∀ x y, k t x y ≤ C*t^(-(dh/dw))*
      Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))) := by
    intro t ht x y
    simpa only [k, PositiveTimeHeat.zeroExtend_of_pos p ht, neg_div] using hupper t ht x y
  have hlaw0 : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
      (P x).real (B t ⁻¹' E) = ∫ y in E, k t x y ∂μ := by
    intro t ht x E hE
    simpa only [k, PositiveTimeHeat.zeroExtend_of_pos p (show (0:ℝ) < t from ht)] using
      hlaw t ht x E hE
  have hdw0 : 0 < dw := zero_lt_two.trans_le hdw
  have hdim : dw*(dh/dw) = dh := by
    calc
      _ = dh*(dw/dw) := by ring
      _ = dh := by rw [div_self hdw0.ne', mul_one]
  obtain ⟨κ,A,hκ,hκ1,hA,hw⟩ := StructuralWeakBakryEmery.exists_estimate μ k P ℱ B hadapt
    (StrongMarkovStateProperty.finiteStoppingState_of_joint P ℱ B hB hsmp) hpath
    (dh/dw) dw c C (one_lt_two.trans_le hdw) hc hC hlaw0 hl0 hu0 hp0
    dh cV CV hcV hvolL hvolU (div_pos hdh hdw0).le hdim hCV heat
  refine ⟨κ,A,hκ,hκ1,hA,?_⟩
  intro t ht f hf x y
  simpa only [HeatSpatialSmoothing.average, k, PositiveTimeHeat.zeroExtend_of_pos p ht] using
    hw t ht f hf x y

end BCCK.SourceStructuralWeakBakryEmery
