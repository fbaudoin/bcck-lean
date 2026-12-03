module
public import BCCK.HeatRowsJointContinuity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Original spatial L² rows on an integrable positive-time window

The genuine r<1 heat bound controls the singular zero-time endpoint. This
constructs original real-time L² row classes and proves their spatial continuity
before translating the time window to terminal convolution kernels.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal Classical
noncomputable section
namespace BCCK.HeatWindowRows
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (hcont : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))

/-- Literal positive-time row, extended by zero outside the fixed finite window. -/
def raw (S : ℝ) (x : X) (u : ℝ) : Lp ℝ 2 μ :=
  if hu : u ∈ Ioo (0 : ℝ) S then HeatRows.row μ p hp hsym hCK u hu.1 x else 0

include hcont in
/-- Windowed original rows have genuine real-time strong measurability. -/
theorem stronglyMeasurable_raw (S : ℝ) (x : X) :
    StronglyMeasurable (raw μ p hp hsym hCK S x) := by
  have hc : Continuous (fun u : Ioo (0 : ℝ) S ↦
      HeatRows.row μ p hp hsym hCK u u.2.1 x) :=
    (HeatRowsJointContinuity.continuous_row μ p hp hsym hCK hcont).comp
      (show Continuous (fun u : Ioo (0 : ℝ) S ↦
        ((⟨u.1, u.2.1⟩ : {t : ℝ // 0 < t}), x)) by fun_prop)
  exact hc.stronglyMeasurable.dite stronglyMeasurable_const measurableSet_Ioo

/-- The fixed real-time power envelope for squared row norms. -/
def envelope (r C S : ℝ) (u : ℝ) : ℝ :=
  (Ioo (0 : ℝ) S).indicator (fun u ↦ (C * 2 ^ (-r)) * u ^ (-r)) u

/-- The original white condition r<1 makes this actual zero-endpoint envelope integrable. -/
theorem integrable_envelope (r C S : ℝ) (hr : r < 1) (hS : 0 < S) :
    Integrable (envelope r C S) volume := by
  have hi : IntegrableOn (fun u : ℝ ↦ u ^ (-r)) (Ioc 0 S) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -r))
  exact (integrable_indicator_iff measurableSet_Ioo).mpr
    ((hi.mono_set Ioo_subset_Ioc_self).const_mul (C * 2 ^ (-r)))

omit [TopologicalSpace X] in
/-- Original row squares satisfy the fixed envelope at every real time and spatial point. -/
theorem norm_raw_sq_le (r C : ℝ) (_hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (x : X) (u : ℝ) :
    ‖raw μ p hp hsym hCK S x u‖ ^ 2 ≤ envelope r C S u := by
  by_cases h : u ∈ Ioo (0 : ℝ) S
  · simp only [raw, dite_eq_left h, envelope, indicator_of_mem h]
    exact HeatRows.norm_row_sq_le μ p hp hsym hCK r C hu u h.1 x
  · simp only [raw, dite_eq_right h, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      envelope, indicator_of_notMem h, le_refl]

include hcont in
/-- The original windowed rows define a genuine Bochner L² real-time class. -/
theorem memLp_raw (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (hS : 0 < S) (x : X) :
    MemLp (raw μ p hp hsym hCK S x) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_raw μ p hp hsym hCK hcont S x).aestronglyMeasurable).mpr
  have hm : AEStronglyMeasurable
      (fun u ↦ ‖raw μ p hp hsym hCK S x u‖ ^ 2) volume := by
    have hm := (stronglyMeasurable_raw μ p hp hsym hCK hcont S x).norm.measurable
    exact (hm.pow_const 2).aestronglyMeasurable
  apply (integrable_envelope r C S hr hS).mono hm
  exact Eventually.of_forall (fun u ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_raw_sq_le μ p hp hsym hCK r C hC hu S x u).trans (le_abs_self _))

/-- The actual original real-time class of finite-window rows. -/
def field (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (hS : 0 < S) (x : X) :
    Lp (Lp ℝ 2 μ) 2 (volume : Measure ℝ) :=
  (memLp_raw μ p hp hsym hCK hcont r C hr hC hu S hS x).toLp
    (raw μ p hp hsym hCK S x)

/-- The chosen actual window class has the literal original spatial L² rows a.e. in time. -/
theorem field_ae (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (hS : 0 < S) (x : X) :
    field μ p hp hsym hCK hcont r C hr hC hu S hS x =ᵐ[volume]
      raw μ p hp hsym hCK S x :=
  (memLp_raw μ p hp hsym hCK hcont r C hr hC hu S hS x).coeFn_toLp

include hcont in
/-- Every original time section is continuous in the spatial parameter. -/
theorem continuous_raw (S u : ℝ) : Continuous (fun x ↦ raw μ p hp hsym hCK S x u) := by
  by_cases hu : u ∈ Ioo (0 : ℝ) S
  · simp only [raw, dite_eq_left hu]
    exact (HeatRowsJointContinuity.continuous_row μ p hp hsym hCK hcont).comp
      (show Continuous (fun x : X ↦ ((⟨u, hu.1⟩ : {t : ℝ // 0 < t}), x)) by fun_prop)
  · simp only [raw, dite_eq_right hu]
    exact continuous_const

omit [TopologicalSpace X] in
/-- A genuine common integrable envelope controls the squared distance of any two rows. -/
theorem norm_sub_raw_sq_le (r C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (x y : X) (u : ℝ) :
    ‖raw μ p hp hsym hCK S x u - raw μ p hp hsym hCK S y u‖ ^ 2 ≤
      4 * envelope r C S u := by
  have hx := norm_raw_sq_le μ p hp hsym hCK r C hC hu S x u
  have hy := norm_raw_sq_le μ p hp hsym hCK r C hC hu S y u
  have hn := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (norm_sub_le (raw μ p hp hsym hCK S x u) (raw μ p hp hsym hCK S y u))
  nlinarith [sq_nonneg (‖raw μ p hp hsym hCK S x u‖ - ‖raw μ p hp hsym hCK S y u‖)]

/-- Actual nested L² distance is the genuine integral of the original row-square distances. -/
theorem dist_field_sq (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (hS : 0 < S) (x y : X) :
    dist (field μ p hp hsym hCK hcont r C hr hC hu S hS x)
      (field μ p hp hsym hCK hcont r C hr hC hu S hS y) ^ 2 =
      ∫ u, ‖raw μ p hp hsym hCK S x u - raw μ p hp hsym hCK S y u‖ ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (field μ p hp hsym hCK hcont r C hr hC hu S hS x)
    (field μ p hp hsym hCK hcont r C hr hC hu S hS y),
    field_ae μ p hp hsym hCK hcont r C hr hC hu S hS x,
    field_ae μ p hp hsym hCK hcont r C hr hC hu S hS y] with u hsub hx hy
  rw [hsub, Pi.sub_apply, hx, hy, real_inner_self_eq_norm_sq]

/-- The actual original real-time window class is continuous in space under r<1. -/
theorem continuous_field [FirstCountableTopology X] (r C : ℝ) (hr : r < 1) (hC : 0 ≤ C)
    (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r)) (S : ℝ) (hS : 0 < S) :
    Continuous (field μ p hp hsym hCK hcont r C hr hC hu S hS) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  have hi : Continuous (fun x : X ↦
      ∫ u, ‖raw μ p hp hsym hCK S x u - raw μ p hp hsym hCK S x₀ u‖ ^ 2) := by
    apply continuous_of_dominated (bound := fun u ↦ 4 * envelope r C S u)
    · intro x
      have hm := (stronglyMeasurable_raw μ p hp hsym hCK hcont S x).sub
        (stronglyMeasurable_raw μ p hp hsym hCK hcont S x₀)
      exact (hm.norm.measurable.pow_const 2).aestronglyMeasurable
    · intro x
      exact Eventually.of_forall (fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_sub_raw_sq_le μ p hp hsym hCK r C hC hu S x x₀ u)
    · exact (integrable_envelope r C S hr hS).const_mul 4
    · exact Eventually.of_forall (fun u ↦
        (((continuous_raw μ p hp hsym hCK hcont S u).sub continuous_const).norm.pow 2))
  have hsquared : Continuous (fun x : X ↦
      dist (field μ p hp hsym hCK hcont r C hr hC hu S hS x)
        (field μ p hp hsym hCK hcont r C hr hC hu S hS x₀) ^ 2) := by
    simpa only [dist_field_sq] using hi
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.comp hsquared).continuousAt (x := x₀)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg,
    dist_self, abs_zero] using h.tendsto

end BCCK.HeatWindowRows
