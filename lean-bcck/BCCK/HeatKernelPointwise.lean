module

public import BCCK.PositiveTimeHeat
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # From almost-everywhere heat identities to literal spatial identities

The convolution-continuity argument uses a bounded second heat slice and an
integrable first row. In particular it does not use CK to prove its own
continuity. The measure-level Markov and symmetry identities remain explicit
premises here; their derivation from the source process/form is separate.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology ENNReal
noncomputable section

namespace BCCK.HeatKernelPointwise

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X)

omit [BorelSpace X] in
/-- The actual lower Ahlfors bound gives positive measure to every nonempty open set. -/
theorem openPos_of_lower (dh c : ℝ) (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * r ^ dh) ≤ μ (Metric.ball x r)) : Measure.IsOpenPosMeasure μ := by
  constructor
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hp : 0 < ENNReal.ofReal (c * r ^ dh) :=
    ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr _))
  exact ne_of_gt (hp.trans_le ((hlower x r hr).trans (measure_mono hsub)))

/-- A bounded continuous second slice makes convolution against any integrable row continuous. -/
theorem continuous_convolution (K : X → X → ℝ)
    (hK : Continuous (Function.uncurry K)) (B : ℝ)
    (hbound : ∀ z y, ‖K z y‖ ≤ B) (f : X → ℝ) (hf : Integrable f μ) :
    Continuous (fun y ↦ ∫ z, f z * K z y ∂μ) := by
  apply continuous_of_dominated (bound := fun z ↦ ‖f z‖ * B)
  · intro y
    exact hf.aestronglyMeasurable.mul
      ((hK.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · intro y
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z y) (norm_nonneg _)
  · exact hf.norm.mul_const B
  · filter_upwards with z
    exact continuous_const.mul (hK.comp (continuous_const.prodMk continuous_id))

/-- The same actual bound gives genuine integrability at every target point. -/
theorem integrable_convolution (K : X → X → ℝ)
    (hK : Continuous (Function.uncurry K)) (B : ℝ)
    (hbound : ∀ z y, ‖K z y‖ ≤ B) (f : X → ℝ) (hf : Integrable f μ) (y : X) :
    Integrable (fun z ↦ f z * K z y) μ := by
  apply (hf.norm.mul_const B).mono'
    (hf.aestronglyMeasurable.mul
      ((hK.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
  filter_upwards with z
  change ‖f z * K z y‖ ≤ ‖f z‖ * B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound z y) (norm_nonneg _)

/-- For each starting point, an a.e. CK identity becomes literal at every target point. -/
theorem chapmanKolmogorov [Measure.IsOpenPosMeasure μ]
    (p : ℝ → X → X → ℝ)
    (hcont : ∀ t > 0, Continuous (Function.uncurry (p t)))
    (hrow : ∀ t > 0, ∀ x, Integrable (p t x) μ)
    (hbound : ∀ t > 0, ∃ B : ℝ, ∀ z y, ‖p t z y‖ ≤ B)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x,
      (fun y ↦ ∫ z, p s x z * p t z y ∂μ) =ᵐ[μ] p (s + t) x) :
    ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y := by
  intro s hs t ht x y
  obtain ⟨B, hB⟩ := hbound t ht
  refine ⟨integrable_convolution μ (p t) (hcont t ht) B hB (p s x) (hrow s hs x) y, ?_⟩
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq (hCK s hs t ht x)
    (continuous_convolution μ (p t) (hcont t ht) B hB (p s x) (hrow s hs x))
    ((hcont (s + t) (add_pos hs ht)).comp (continuous_const.prodMk continuous_id))) y

omit [BorelSpace X] in
/-- Separate continuity upgrades iterated a.e. symmetry without assuming product support. -/
theorem symmetric [Measure.IsOpenPosMeasure μ] (K : X → X → ℝ)
    (hcont : Continuous (Function.uncurry K))
    (hsym : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = K y x) : ∀ x y, K x y = K y x := by
  have hgood : ∀ᵐ x ∂μ, ∀ y, K x y = K y x := by
    filter_upwards [hsym] with x hx
    exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hx
      (hcont.comp (continuous_const.prodMk continuous_id))
      (hcont.comp (continuous_id.prodMk continuous_const)))
  intro x y
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq
    (hgood.mono (fun _ hx ↦ hx y))
    (hcont.comp (continuous_id.prodMk continuous_const))
    (hcont.comp (continuous_const.prodMk continuous_id))) x

end BCCK.HeatKernelPointwise
