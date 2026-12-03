module

public import BCCK.HeatSpatialSmoothing

/-! # Actual original bounded initial profiles under the heat kernel

Positive-time kernel averages are genuinely integrable on the original space.
The time-zero value retains the chosen original representative; the uniform
pointwise bound is asserted only at positive times, as needed in the recursion.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.HeatInitialProfile
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (f : X → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

/-- The literal original heat evolution, retaining its specified initial representative. -/
def value (t : ℝ) (x : X) : ℝ :=
  if 0 < t then HeatSpatialSmoothing.average μ p t f x else f x

omit [SFinite μ] in
/-- Exact original initial value. -/
@[simp] theorem value_zero (x : X) : value μ p f 0 x = f x := by
  simp [value]

include hmass hfb in
omit [SFinite μ] in
/-- Every positive-time original integral is genuinely absolutely integrable. -/
theorem integrable (t : ℝ) (ht : 0 < t) (x : X) :
    Integrable (fun y ↦ p t x y * f y) μ :=
  HeatSpatialSmoothing.integrable_average μ p hmass t ht f hfb x

include hp hf in
/-- The actual initial heat field is jointly measurable, including its time-zero branch. -/
theorem measurable_value : Measurable (fun q : ℝ × X ↦ value μ p f q.1 q.2) := by
  have hm : Measurable (fun q : (ℝ × X) × X ↦ p q.1.1 q.1.2 q.2 * f q.2) :=
    (hp.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
      (hf.comp measurable_snd)
  have hi : Measurable (fun q : ℝ × X ↦ ∫ y, p q.1 q.2 y * f y ∂μ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact hi.ite (measurableSet_lt measurable_const measurable_fst) (hf.comp measurable_snd)

include hn hmass hfb in
omit [SFinite μ] in
/-- Exact original essential norm controls every positive-time point, without pointwise input bounds. -/
theorem abs_value_le (t : ℝ) (ht : 0 < t) (x : X) :
    |value μ p f t x| ≤ lpNorm f ∞ μ := by
  rw [value, ite_eq_left ht, ← Real.norm_eq_abs]
  exact HeatSpatialSmoothing.norm_average_le μ p hn hmass t ht f hfb x

include hn hmass hfb in
omit [SFinite μ] in
/-- The exact deterministic initial second-moment bound used in the source heat recursion. -/
theorem square_value_le (t : ℝ) (ht : 0 < t) (x : X) :
    value μ p f t x ^ 2 ≤ (lpNorm f ∞ μ) ^ 2 := by
  have h := abs_value_le μ p hn hmass f hfb t ht x
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) lpNorm_nonneg).mpr h

end BCCK.HeatInitialProfile
