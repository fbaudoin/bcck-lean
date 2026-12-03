module

public import BCCK.HeatStrongFeller
public import BCCK.SourceHeatKernelProperties

/-! # Strong Feller continuity for the actual source starting laws

The literal original transition formula identifies each expectation with its
original heat-density integral. Probability of the original laws gives row
mass; no extra normalization premise is supplied. This does not construct a
Hunt process, a Dirichlet form, or an extension of the L² semigroup.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace BCCK.SourceStrongFeller

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω]

/-- Actual original-law transition averages are bounded continuous at every positive time. -/
theorem expectation (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (d : SourceHeatKernelProperties.TransitionData μ p Ω)
    (t : ℝ≥0) (ht : 0 < t) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Continuous (fun x ↦ ∫ ω, f (d.path t ω) ∂d.law x) ∧
      ∀ x, ‖∫ ω, f (d.path t ω) ∂d.law x‖ ≤ C := by
  let : ∀ x, IsProbabilityMeasure (d.law x) := d.probability
  have hm : ∀ s > 0, ∀ x, ∫ y, p s x y ∂μ = 1 := by
    intro s hs x
    have h := HeatTransitionExpectation.row_mass μ (d.law x) (d.path s.toNNReal)
      (p (s.toNNReal : ℝ)) x (d.density s.toNNReal (Real.toNNReal_pos.mpr hs) x)
    simpa only [Real.coe_toNNReal s hs.le] using h
  have htr : (0 : ℝ) < t := ht
  have hc : Continuous (Function.uncurry (p t)) := by
    change Continuous (fun q : X × X ↦ p t q.1 q.2)
    simpa only [PositiveTimeHeat.zeroExtend_of_pos _ htr] using
      PositiveTimeHeat.continuous_slice p hp t ht
  have he : (fun x ↦ ∫ ω, f (d.path t ω) ∂d.law x) =
      (fun x ↦ ∫ y, p t x y * f y ∂μ) := by
    funext x
    rw [← integral_map_of_stronglyMeasurable (d.measurable_path t) hf.stronglyMeasurable,
      HeatTransitionExpectation.law_eq μ (d.law x) (d.path t) (d.measurable_path t)
        (p t) (hn t ht) x (d.density t ht x)]
    have hr : Measurable (fun y ↦ ENNReal.ofReal (p t x y)) :=
      (hc.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    rw [HeatL2Operator.rowMeasure, integral_withDensity_eq_integral_toReal_smul hr
      (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (hn t ht x y), smul_eq_mul]
  have h := HeatStrongFeller.positive_time μ p hp hn hm t ht f hf C hC
  constructor
  · rw [he]
    exact h.1
  · intro x
    rw [congrFun he x]
    exact h.2 x

end BCCK.SourceStrongFeller
