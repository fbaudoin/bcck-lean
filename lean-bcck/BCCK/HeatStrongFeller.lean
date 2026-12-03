module

public import BCCK.PositiveTimeHeat

/-! # Strong Feller continuity of original normalized heat densities

The minimum of two probability densities is dominated by one fixed density.
This proves L¹ continuity without a common integrable bound on nearby rows,
even when the original spatial measure has infinite total mass. The final
adapter retains the original positive-time kernel. No process is constructed.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace BCCK.HeatStrongFeller
section Generic

variable {A X : Type*} [TopologicalSpace A] [FirstCountableTopology A]
  [MeasurableSpace X] (μ : Measure X) (p : A → X → ℝ)
  (hi : ∀ a, Integrable (p a) μ) (hn : ∀ a x, 0 ≤ p a x)
  (hm : ∀ a, ∫ x, p a x ∂μ = 1)

include hi hm in
omit [TopologicalSpace A] [FirstCountableTopology A] in
/-- Exact L¹ distance identity for normalized integrable densities. -/
theorem integral_abs_sub (a b : A) :
    (∫ x, |p a x - p b x| ∂μ) = 2 - 2 * ∫ x, min (p a x) (p b x) ∂μ := by
  have he : (fun x ↦ |p a x - p b x|) =
      (fun x ↦ (p a x + p b x) - 2 * min (p a x) (p b x)) := by
    funext x
    rcases le_total (p a x) (p b x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hadd : Integrable (fun x ↦ p a x + p b x) μ := (hi a).add (hi b)
  have hmin : Integrable (fun x ↦ min (p a x) (p b x)) μ := (hi a).inf (hi b)
  rw [he, integral_sub hadd (hmin.const_mul 2),
    integral_add (hi a) (hi b), integral_const_mul, hm a, hm b]
  ring

include hi hn hm in
/-- Pointwise continuity of nonnegative normalized rows gives actual L¹ continuity. -/
theorem continuousAt_l1 (a : A) (hc : ∀ x, ContinuousAt (fun b ↦ p b x) a) :
    ContinuousAt (fun b ↦ ∫ x, |p b x - p a x| ∂μ) a := by
  have hmin : ContinuousAt (fun b ↦ ∫ x, min (p b x) (p a x) ∂μ) a := by
    apply continuousAt_of_dominated (bound := p a)
    · exact Eventually.of_forall (fun b ↦ ((hi b).inf (hi a)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun b ↦ Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn b x) (hn a x))]
        exact min_le_right _ _))
    · exact hi a
    · exact Eventually.of_forall (fun x ↦ (hc x).min continuousAt_const)
  have he : (fun b ↦ ∫ x, |p b x - p a x| ∂μ) =
      (fun b ↦ 2 - 2 * ∫ x, min (p b x) (p a x) ∂μ) := by
    funext b
    exact integral_abs_sub μ p hi hm b a
  rw [he]
  exact continuousAt_const.sub (continuousAt_const.mul hmin)
include hi hn hm in
/-- Every bounded Borel observable has continuous transition averages. -/
theorem continuousAt_bounded_integral (a : A)
    (hc : ∀ x, ContinuousAt (fun b ↦ p b x) a)
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    ContinuousAt (fun b ↦ ∫ x, p b x * f x ∂μ) a := by
  have hint (b : A) : Integrable (fun x ↦ p b x * f x) μ :=
    (hi b).mul_bdd hf.aestronglyMeasurable (Eventually.of_forall hC)
  have hd : Tendsto (fun b ↦ ∫ x, |p b x - p a x| ∂μ) (𝓝 a) (𝓝 0) := by
    have h := continuousAt_l1 μ p hi hn hm a hc
    change Tendsto (fun b ↦ ∫ x, |p b x - p a x| ∂μ) (𝓝 a)
      (𝓝 (∫ x, |p a x - p a x| ∂μ)) at h
    simpa only [sub_self, abs_zero, integral_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun b ↦ norm_nonneg _)) _
    (by simpa using (tendsto_const_nhds.mul hd :
      Tendsto (fun b ↦ C * ∫ x, |p b x - p a x| ∂μ) (𝓝 a) (𝓝 (C * 0))))
  apply Eventually.of_forall
  intro b
  rw [← integral_sub (hint b) (hint a)]
  have he : (fun x ↦ p b x * f x - p a x * f x) =
      (fun x ↦ (p b x - p a x) * f x) := by funext x; ring
  rw [he]
  have hnint : Integrable (fun x ↦ C * |p b x - p a x|) μ :=
    (((hi b).sub (hi a)).norm).const_mul C
  calc
    ‖∫ x, (p b x - p a x) * f x ∂μ‖ ≤
        ∫ x, C * |p b x - p a x| ∂μ := by
      apply norm_integral_le_of_norm_le hnint
      apply Eventually.of_forall
      intro x
      rw [norm_mul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
    _ = C * ∫ x, |p b x - p a x| ∂μ := integral_const_mul _ _
include hi hn hm in
omit [TopologicalSpace A] [FirstCountableTopology A] in
/-- The original bound on the observable bounds its transition averages. -/
theorem norm_integral_le (a : A) (f : X → ℝ) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, p a x * f x ∂μ‖ ≤ C := by
  calc
    ‖∫ x, p a x * f x ∂μ‖ ≤ ∫ x, C * p a x ∂μ := by
      apply norm_integral_le_of_norm_le ((hi a).const_mul C)
      apply Eventually.of_forall
      intro x
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hn a x), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (hn a x)
    _ = C := by rw [integral_const_mul, hm a, mul_one]
end Generic

/-- Literal row mass one itself proves genuine row integrability. -/
theorem integrable_rows {A X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : A → X → ℝ) (hm : ∀ a, ∫ x, p a x ∂μ = 1) (a : A) :
    Integrable (p a) μ := by
  apply Integrable.of_integral_ne_zero
  rw [hm a]
  norm_num

/-- At every original positive time, the original heat kernel maps bounded Borel
observables to bounded continuous functions. This is only the analytic clause
following source `hyp:dirichlet-form`, not a Hunt-process existence theorem. -/
theorem positive_time {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
    (t : ℝ) (ht : 0 < t) (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Continuous (fun x ↦ ∫ y, p t x y * f y ∂μ) ∧
      ∀ x, ‖∫ y, p t x y * f y ∂μ‖ ≤ C := by
  have hi := integrable_rows μ (p t) (hm t ht)
  have hc : Continuous (fun q : X × X ↦ p t q.1 q.2) := by
    simpa only [PositiveTimeHeat.zeroExtend_of_pos _ ht] using
      PositiveTimeHeat.continuous_slice p hp t ht
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_bounded_integral μ (p t) hi (hn t ht) (hm t ht) x
      (fun y ↦ (hc.comp (continuous_id.prodMk continuous_const)).continuousAt) f hf C hC
  · exact fun x ↦ norm_integral_le μ (p t) hi (hn t ht) (hm t ht) x f C hC

end BCCK.HeatStrongFeller
