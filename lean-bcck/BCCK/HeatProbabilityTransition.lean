module
public import BCCK.SourceHeatKernelProperties
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! # The probability transition kernel at every time and starting point -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.HeatProbabilityTransition

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)

/-- The exact normalized row density in jointly measurable time and space coordinates. -/
def density (t : ℝ) (x y : X) : ℝ≥0∞ := ENNReal.ofReal (p t x y)

include k in
theorem density_measurable :
    Measurable (fun z : (ℝ≥0 × X) × X ↦ density p z.1.1 z.1.2 z.2) := by
  have hm : Measurable (fun z : (ℝ≥0 × X) × X ↦
    ((z.1.1:ℝ),(z.1.2,z.2))) :=
    (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (k.measurable.comp hm).ennreal_ofReal

include k in
theorem density_slice (t : ℝ) :
    Measurable (fun z : X × X ↦ density p t z.1 z.2) :=
  (k.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

include k in
theorem density_row (t : ℝ) (x : X) : Measurable (density p t x) := by
  let emb : X → X × X := fun y ↦ (x,y)
  have hEmb : Measurable emb := measurable_const.prodMk measurable_id
  change Measurable ((fun z : X × X ↦ density p t z.1 z.2) ∘ emb)
  exact (density_slice μ p k t).comp hEmb

variable [SigmaFinite μ]

/-- Positive-time probability rows jointly measurable in time and initial point. -/
def weighted (_ : SourceHeatKernelProperties.Properties μ p) : Kernel (ℝ≥0 × X) X :=
  (Kernel.const (ℝ≥0 × X) μ).withDensity (fun z y ↦ density p z.1 z.2 y)

theorem weighted_apply (t : ℝ≥0) (x : X) :
    weighted μ p k (t,x) = Measure.withDensity μ (density p t x) := by
  rw [weighted,Kernel.withDensity_apply _ (density_measurable μ p k),Kernel.const_apply]

/-- At time zero the transition is the Dirac law at the actual initial point. -/
def joint : Kernel (ℝ≥0 × X) X :=
  Kernel.piecewise (s := (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × X)))
    (measurable_fst (measurableSet_Ioi (a := (0:ℝ≥0))))
    (weighted μ p k) (Kernel.deterministic Prod.snd measurable_snd)

theorem joint_pos (t : ℝ≥0) (ht : 0 < t) (x : X) :
    joint μ p k (t,x) = Measure.withDensity μ (density p t x) := by
  rw [joint,Kernel.piecewise_apply,ite_eq_left (show (t,x) ∈ (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × X)) from ht)]
  exact weighted_apply μ p k t x

theorem joint_zero (x : X) : joint μ p k (0,x) = Measure.dirac x := by
  rw [joint,Kernel.piecewise_apply,ite_eq_right (show (0,x) ∉ (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × X)) from lt_irrefl 0),
    Kernel.deterministic_apply]

instance : IsMarkovKernel (joint μ p k) where
  isProbabilityMeasure z := by
    obtain ⟨t,x⟩ := z
    by_cases h : 0 < t
    · refine ⟨?_⟩
      rw [joint_pos μ p k t h x,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      change (∫⁻ y, ENNReal.ofReal (p t x y) ∂μ) = 1
      rw [← ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_integral_ne_zero (by rw [k.mass t h x]; exact one_ne_zero))
        (Filter.Eventually.of_forall (k.nonneg t h x)), k.mass t h x, ENNReal.ofReal_one]
    · rw [show t = 0 from nonpos_iff_eq_zero.mp (not_lt.mp h),joint_zero μ p k]
      infer_instance

def transition (t : ℝ≥0) : Kernel X X :=
  (joint μ p k).comap (fun x ↦ (t,x)) (measurable_const.prodMk measurable_id)

instance (t : ℝ≥0) : IsMarkovKernel (transition μ p k t) := by
  unfold transition
  infer_instance

theorem transition_pos (t : ℝ≥0) (ht : 0 < t) (x : X) :
    transition μ p k t x = Measure.withDensity μ (density p t x) :=
  joint_pos μ p k t ht x

@[simp] theorem transition_zero : transition μ p k 0 = Kernel.id := by
  ext x U hU
  change joint μ p k (0,x) U = _
  rw [joint_zero μ p k]
  rfl

include k in
omit [SigmaFinite μ] in
theorem density_add (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : X) :
    density p (s+t) x y = ∫⁻ z, density p s x z * density p t z y ∂μ := by
  obtain ⟨hi,he⟩ := k.chapman s hs t ht x y
  unfold density
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z ↦ mul_nonneg
      (k.nonneg s hs x z) (k.nonneg t ht z y))]
  exact lintegral_congr (fun z ↦ ENNReal.ofReal_mul (k.nonneg s hs x z))

theorem transition_apply_pos (t : ℝ≥0) (ht : 0 < t) (x : X)
    (U : Set X) (hU : MeasurableSet U) :
    transition μ p k t x U = ∫⁻ y in U, density p t x y ∂μ := by
  rw [transition_pos μ p k t ht x,withDensity_apply _ hU]

set_option maxHeartbeats 400000 in
theorem compose_pos (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    transition μ p k t ∘ₖ transition μ p k s = transition μ p k (s+t) := by
  apply Kernel.ext_iff'.mpr
  intro x U hU
  have hm : Measurable (fun z ↦ ∫⁻ y in U, density p t z y ∂μ) :=
    (density_slice μ p k t).lintegral_prod_right' (ν := Measure.restrict μ U)
  have hmx := density_row μ p k (s:ℝ) x
  rw [Kernel.comp_apply' _ _ _ hU,transition_pos μ p k s hs x,
    transition_apply_pos μ p k (s+t) (add_pos hs ht) x U hU]
  simp_rw [transition_apply_pos μ p k t ht _ U hU]
  rw [lintegral_withDensity_eq_lintegral_mul _ hmx hm]
  calc
    _ = ∫⁻ z, ∫⁻ y in U, density p s x z * density p t z y ∂μ ∂μ := by
      apply lintegral_congr
      intro z
      rw [lintegral_const_mul _ (density_row μ p k (t:ℝ) z)]
      rfl
    _ = ∫⁻ y in U, ∫⁻ z, density p s x z * density p t z y ∂μ ∂μ :=
      lintegral_lintegral_swap ((hmx.comp measurable_fst).mul (density_slice μ p k t)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [NNReal.coe_add,density_add μ p k s t hs ht x y]

/-- Exact Chapman–Kolmogorov for the actual probability measures, including time zero. -/
theorem compose (s t : ℝ≥0) : transition μ p k t ∘ₖ transition μ p k s = transition μ p k (s+t) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_add,transition_zero μ p k,Kernel.comp_id]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [add_zero,transition_zero μ p k,Kernel.id_comp]
  exact compose_pos μ p k s t (pos_iff_ne_zero.mpr hs) (pos_iff_ne_zero.mpr ht)

end BCCK.HeatProbabilityTransition
