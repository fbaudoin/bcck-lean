module
public import BCCK.HeatProbabilityTransition
public import BCCK.HeatStrongFeller
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Positive-time continuity of the actual heat transition probabilities -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section

namespace BCCK.HeatTransitionContinuity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)

local notation "I" => Ioi (0 : ℝ≥0)
local notation "K" => HeatProbabilityTransition.transition μ p k

omit [MetricSpace X] [BorelSpace X] in
/-- The heat transition computes observables by integration against the literal row. -/
theorem integral_row (t : ℝ≥0) (ht : 0 < t) (x : X) (f : X → ℝ) :
    (∫ y, f y ∂K t x) = ∫ y, p t x y * f y ∂μ := by
  rw [HeatProbabilityTransition.transition_pos μ p k t ht x,
    integral_withDensity_eq_integral_toReal_smul
      (HeatProbabilityTransition.density_row μ p k t x)
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (ENNReal.ofReal (p t x y)).toReal * f y = _
  rw [ENNReal.toReal_ofReal (k.nonneg t (NNReal.coe_pos.mpr ht) x y)]

omit [BorelSpace X] in
/-- Joint positive-time heat continuity holds for every bounded measurable test. -/
theorem continuous_average
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) :
    Continuous (fun a : I × X ↦ ∫ y, f y ∂K a.1 a.2) := by
  let W (a : I × X) := p a.1 a.2
  have hc (y : X) : Continuous (fun a ↦ W a y) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have ho : IsOpen {q : ℝ × (X × X) | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    have hm : Continuous (fun z : I × X ↦ (((z.1 : ℝ≥0) : ℝ),(z.2,y))) := by fun_prop
    exact (hp.continuousAt (ho.mem_nhds a.1.property)).comp hm.continuousAt
  have hEq : (fun a : I × X ↦ ∫ y, f y ∂K a.1 a.2) =
      (fun a ↦ ∫ y, W a y * f y ∂μ) :=
    funext fun a ↦ integral_row μ p k a.1 a.1.property a.2 f
  rw [hEq]
  apply continuous_iff_continuousAt.mpr
  intro a
  let P := fun b : I × X ↦ k.mass b.1 (NNReal.coe_pos.mpr b.1.property) b.2
  exact HeatStrongFeller.continuousAt_bounded_integral μ W
    (HeatStrongFeller.integrable_rows μ W P)
    (fun b z ↦ k.nonneg b.1 (NNReal.coe_pos.mpr b.1.property) b.2 z)
    P a (fun z ↦ (hc z).continuousAt) f hf C hC

/-- The genuine positive-time probability kernels vary weakly continuously. -/
theorem continuous_probabilities
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1}) :
    Continuous (fun a : I × X ↦ (K a.1 a.2).toProbabilityMeasure) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  exact continuous_average μ p k hp f f.continuous.measurable ‖f‖ f.norm_coe_le_norm

theorem continuous_lintegral (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (g : X → ℝ≥0∞) (hg : Continuous g)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (hgb : ∀ y, g y ≤ B) :
    ContinuousOn (fun v : ℝ≥0 × X ↦ ∫⁻ y, g y ∂K v.1 v.2) {v | 0 < v.1} := by
  let f (z : X) := (g z).toReal
  have hf : Measurable f := ENNReal.measurable_toReal.comp hg.measurable
  have hfb (z : X) : ‖f z‖ ≤ B.toReal := by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hB (hgb z)
  have hei (t : ℝ≥0) (x : X) :
      (∫⁻ y, g y ∂K t x) = ENNReal.ofReal (∫ y, f y ∂K t x) := by
    have h : Integrable f (K t x) :=
      Integrable.of_bound hf.aestronglyMeasurable B.toReal (Eventually.of_forall hfb)
    rw [ofReal_integral_eq_lintegral_ofReal h
      (Eventually.of_forall (fun _ ↦ ENNReal.toReal_nonneg))]
    exact lintegral_congr (fun z ↦
      (ENNReal.ofReal_toReal ((hgb z).trans_lt hB.lt_top).ne).symm)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let J := {v : ℝ≥0 × X | 0 < v.1}
  let F (a : J) : Set.Ioi (0 : ℝ≥0) × X := (⟨a.1.1,a.2⟩,a.1.2)
  have hF : Continuous F := by fun_prop
  have hc := ENNReal.continuous_ofReal.comp ((continuous_average μ p k hp f hf B.toReal hfb).comp hF)
  have he : (fun a : J ↦ ∫⁻ y, g y ∂K a.1.1 a.1.2) =
      (fun a : J ↦ ENNReal.ofReal (∫ y, f y ∂K (F a).1 (F a).2)) :=
    funext fun a ↦ hei a.1.1 a.1.2
  change Continuous (fun a : J ↦ ∫⁻ y, g y ∂K a.1.1 a.1.2)
  rw [he]
  exact hc

end BCCK.HeatTransitionContinuity
