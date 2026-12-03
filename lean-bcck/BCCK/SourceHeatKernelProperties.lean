module

public import BCCK.SourceSemigroupKernelSymmetry
public import BCCK.StrongMarkovHeatDensity
public import BCCK.SubGaussianKernelBounds

/-! # A single derived heat-kernel contract from original source component data

The original semigroup, original unbounded generator and original process use
the same literal kernel p. Neither kernel symmetry nor CK is an input field.
The records specify the components used here; they do not define a complete
Dirichlet form or Hunt process, or assert existence of the geometric examples.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
noncomputable section

namespace BCCK.SourceHeatKernelProperties

variable {X : Type*} [MeasurableSpace X]

/-- Original semigroup/generator components, retaining literal kernel action and generator graph. -/
structure SemigroupData (μ : Measure X) (p : ℝ → X → X → ℝ) where
  operator : ℝ≥0 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ
  comp : ∀ s t, (operator s).comp (operator t) = operator (s + t)
  zero : operator 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)
  continuous : ∀ f, Continuous (fun t : ℝ≥0 ↦ operator t f)
  generator : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ
  selfadjoint : IsSelfAdjoint generator
  graph : ∀ f a : Lp ℝ 2 μ,
    HasDerivWithinAt (fun t : ℝ ↦ SourceSemigroupKernelSymmetry.extend operator t f)
      a (Ici 0) 0 ↔ (f, a) ∈ generator.graph
  kernel : ∀ t : ℝ≥0, 0 < t → ∀ f : Lp ℝ 2 μ,
    (operator t f : X → ℝ) =ᵐ[μ] (fun x ↦ ∫ y, p t x y * f y ∂μ)

/-- Actual starting laws, transition densities and the finite stopping-time Markov component. -/
structure TransitionData (μ : Measure X) (p : ℝ → X → X → ℝ)
    (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  law : X → Measure Ω
  probability : ∀ x, IsProbabilityMeasure (law x)
  path : ℝ≥0 → Ω → X
  measurable_path : ∀ t, Measurable (path t)
  filtration : Filtration ℝ≥0 mΩ
  density : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ A : Set X, MeasurableSet A →
    (law x).real (path t ⁻¹' A) = ∫ y in A, p t x y ∂μ
  strong : ∀ x, StrongMarkovHeatDensity.FiniteStoppingDensity μ (law x) filtration path
    (fun t : ℝ≥0 ↦ p t)

/-- The exact measurable, positive, symmetric, conservative and real-CK kernel consequences. -/
structure Properties (μ : Measure X) (p : ℝ → X → X → ℝ) : Prop where
  measurable : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2)
  nonneg : ∀ t > 0, ∀ x y, 0 ≤ p t x y
  symmetric : ∀ t x y, p t x y = p t y x
  mass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1
  chapman : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y

end BCCK.SourceHeatKernelProperties

namespace BCCK.SourceHeatKernelProperties

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Original Ahlfors, kernel continuity/bounds, semigroup/generator and process data derive
all kernel premises used by the singular covariance construction. -/
theorem of_source_components (μ : Measure X) (o : X) (dh dw cμ Cμ : ℝ) (hcμ : 0 < cμ)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (cμ * r ^ dh) ≤ μ (Metric.ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (Cμ * r ^ dh))
    (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (cH CH : ℝ) (hcH : 0 < cH) (hCH : 0 < CH)
    (hl : ∀ t > 0, ∀ x y, cH * t ^ (-dh / dw) *
      Real.exp (-(CH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
    (hu : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) *
      Real.exp (-(cH * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
    (s : SemigroupData μ p)
    {Ω : Type*} [MeasurableSpace Ω] (d : TransitionData μ p Ω) :
    Properties μ (PositiveTimeHeat.zeroExtend p) := by
  have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh Cμ hupper
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh cμ Cμ hcμ hlower hupper
  have : Measure.IsOpenPosMeasure μ := HeatKernelPointwise.openPos_of_lower μ dh cμ hcμ hlower
  let : ∀ x, IsProbabilityMeasure (d.law x) := d.probability
  have hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y := by
    intro t ht x y
    exact (mul_pos (mul_pos hcH (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).le.trans
      (hl t ht x y)
  have hplain : ∀ t > 0, ∀ x y, p t x y ≤ CH * t ^ (-dh / dw) := by
    simpa only [neg_div] using
      SubGaussianKernelBounds.uniform_upper p (dh / dw) dw cH CH hcH.le hCH.le
        (by simpa only [neg_div] using hu)
  have hslice (t : ℝ) (ht : 0 < t) : Continuous (Function.uncurry (p t)) := by
    change Continuous (fun q : X × X ↦ p t q.1 q.2)
    simpa only [PositiveTimeHeat.zeroExtend_of_pos _ ht] using
      PositiveTimeHeat.continuous_slice p hp t ht
  have hsliceNN (t : ℝ≥0) (ht : 0 < t) : Continuous (Function.uncurry (p t)) :=
    hslice t ht
  have hboundNN : ∀ t : ℝ≥0, 0 < t → ∃ B : ℝ, ∀ x y, ‖p t x y‖ ≤ B := by
    intro t ht
    refine ⟨CH * (t : ℝ) ^ (-dh / dw), ?_⟩
    intro x y
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
    simpa only [neg_div] using hplain t ht x y
  have hsymNN := SourceSemigroupKernelSymmetry.symmetric_of_ahlfors
    μ o dh cμ Cμ hcμ hlower hupper s.operator s.comp s.zero s.continuous
    s.generator s.selfadjoint s.graph (fun t : ℝ≥0 ↦ p t) hsliceNN hboundNN s.kernel
  have hsym : ∀ t > 0, ∀ x y, p t x y = p t y x := by
    intro t ht x y
    have he := hsymNN t.toNNReal (Real.toNNReal_pos.mpr ht) x y
    simpa only [Real.coe_toNNReal t ht.le] using he
  have hCKNN := StrongMarkovHeatDensity.chapmanKolmogorov μ d.law d.filtration
    d.path d.measurable_path (fun t : ℝ≥0 ↦ p t)
    (fun t ht ↦ (hsliceNN t ht).measurable) (fun t ht ↦ hn t ht)
    hsliceNN hboundNN d.density d.strong
  have hCK : ∀ a > 0, ∀ b > 0, ∀ x y,
      Integrable (fun z ↦ p a x z * p b z y) μ ∧
        (∫ z, p a x z * p b z y ∂μ) = p (a + b) x y := by
    intro a ha b hb x y
    have he := hCKNN a.toNNReal (Real.toNNReal_pos.mpr ha) b.toNNReal (Real.toNNReal_pos.mpr hb) x y
    simpa only [NNReal.coe_add, Real.coe_toNNReal a ha.le, Real.coe_toNNReal b hb.le] using he
  refine ⟨PositiveTimeHeat.measurable p hp, fun t _ht x y ↦ PositiveTimeHeat.nonneg p hn t x y,
    PositiveTimeHeat.symmetric p hsym, ?_, PositiveTimeHeat.chapmanKolmogorov μ p hCK⟩
  intro t ht x
  have hm := HeatTransitionExpectation.row_mass μ (d.law x) (d.path t.toNNReal)
    (p (t.toNNReal : ℝ)) x (d.density t.toNNReal (Real.toNNReal_pos.mpr ht) x)
  simpa only [Real.coe_toNNReal t ht.le, PositiveTimeHeat.zeroExtend_of_pos _ ht] using hm

end BCCK.SourceHeatKernelProperties
