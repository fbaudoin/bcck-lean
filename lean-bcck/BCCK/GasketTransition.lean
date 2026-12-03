module
public import BCCK.GasketCanonicalHeat
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! # The canonical probability transition kernel at every time and starting point -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketTransition
open GasketDilationSpace GasketNormalizedMeasure GasketCanonicalHeat

local notation "μ" => normalized
local instance : SigmaFinite μ := GasketNormalizedMeasure.sigmaFinite

/-- The exact normalized row density in jointly measurable time and space coordinates. -/
def density (t : ℝ) (x y : Space) : ℝ≥0∞ := ENNReal.ofReal (kernel t x y)

theorem density_measurable :
    Measurable (fun z : (ℝ≥0 × Space) × Space ↦ density z.1.1 z.1.2 z.2) := by
  have hm : Measurable (fun z : (ℝ≥0 × Space) × Space ↦
    ((z.1.1:ℝ),(z.1.2,z.2))) :=
    (NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_kernel.comp hm).ennreal_ofReal

theorem density_slice (t : ℝ) :
    Measurable (fun z : Space × Space ↦ density t z.1 z.2) :=
  (measurable_kernel.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

theorem density_row (t : ℝ) (x : Space) : Measurable (density t x) := by
  let emb : Space → Space × Space := fun y ↦ (x,y)
  have hEmb : Measurable emb := measurable_const.prodMk measurable_id
  change Measurable ((fun z : Space × Space ↦ density t z.1 z.2) ∘ emb)
  exact (density_slice t).comp hEmb

/-- Positive-time probability rows jointly measurable in time and initial point. -/
def weighted : Kernel (ℝ≥0 × Space) Space :=
  (Kernel.const (ℝ≥0 × Space) μ).withDensity (fun z y ↦ density z.1 z.2 y)

theorem weighted_apply (t : ℝ≥0) (x : Space) :
    weighted (t,x) = Measure.withDensity μ (density t x) := by
  rw [weighted,Kernel.withDensity_apply _ density_measurable,Kernel.const_apply]

/-- At time zero the transition is the Dirac law at the actual initial point. -/
def joint : Kernel (ℝ≥0 × Space) Space :=
  Kernel.piecewise (s := (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × Space)))
    (measurable_fst (measurableSet_Ioi (a := (0:ℝ≥0))))
    weighted (Kernel.deterministic Prod.snd measurable_snd)

theorem joint_pos (t : ℝ≥0) (ht : 0 < t) (x : Space) :
    joint (t,x) = Measure.withDensity μ (density t x) := by
  rw [joint,Kernel.piecewise_apply,ite_eq_left (show (t,x) ∈ (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × Space)) from ht)]
  exact weighted_apply t x

theorem joint_zero (x : Space) : joint (0,x) = Measure.dirac x := by
  rw [joint,Kernel.piecewise_apply,ite_eq_right (show (0,x) ∉ (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × Space)) from lt_irrefl 0),
    Kernel.deterministic_apply]

instance : IsMarkovKernel joint where
  isProbabilityMeasure z := by
    obtain ⟨t,x⟩ := z
    by_cases h : 0 < t
    · refine ⟨?_⟩
      rw [joint_pos t h x,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
      exact preserves_mass t h x
    · rw [show t = 0 from nonpos_iff_eq_zero.mp (not_lt.mp h),joint_zero]
      infer_instance

def transition (t : ℝ≥0) : Kernel Space Space :=
  joint.comap (fun x ↦ (t,x)) (measurable_const.prodMk measurable_id)

instance (t : ℝ≥0) : IsMarkovKernel (transition t) := by
  unfold transition
  infer_instance

theorem transition_pos (t : ℝ≥0) (ht : 0 < t) (x : Space) :
    transition t x = Measure.withDensity μ (density t x) :=
  joint_pos t ht x

@[simp] theorem transition_zero : transition 0 = Kernel.id := by
  ext x U hU
  change joint (0,x) U = _
  rw [joint_zero]
  rfl

theorem density_add (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : Space) :
    density (s+t) x y = ∫⁻ z, density s x z * density t z y ∂μ := by
  obtain ⟨hi,he⟩ := chapman_kolmogorov s t hs ht x y
  unfold density
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun z ↦ mul_nonneg
      (nonnegative_kernel s hs x z) (nonnegative_kernel t ht z y))]
  exact lintegral_congr (fun z ↦ ENNReal.ofReal_mul (nonnegative_kernel s hs x z))

theorem transition_apply_pos (t : ℝ≥0) (ht : 0 < t) (x : Space)
    (U : Set Space) (hU : MeasurableSet U) :
    transition t x U = ∫⁻ y in U, density t x y ∂μ := by
  rw [transition_pos t ht x,withDensity_apply _ hU]

set_option maxHeartbeats 400000 in
theorem compose_pos (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t) :
    transition t ∘ₖ transition s = transition (s+t) := by
  apply Kernel.ext_iff'.mpr
  intro x U hU
  have hm : Measurable (fun z ↦ ∫⁻ y in U, density t z y ∂μ) :=
    (density_slice t).lintegral_prod_right' (ν := Measure.restrict μ U)
  have hmx := density_row (s:ℝ) x
  rw [Kernel.comp_apply' _ _ _ hU,transition_pos s hs x,
    transition_apply_pos (s+t) (add_pos hs ht) x U hU]
  simp_rw [transition_apply_pos t ht _ U hU]
  rw [lintegral_withDensity_eq_lintegral_mul _ hmx hm]
  calc
    _ = ∫⁻ z, ∫⁻ y in U, density s x z * density t z y ∂μ ∂μ := by
      apply lintegral_congr
      intro z
      rw [lintegral_const_mul _ (density_row (t:ℝ) z)]
      rfl
    _ = ∫⁻ y in U, ∫⁻ z, density s x z * density t z y ∂μ ∂μ :=
      lintegral_lintegral_swap ((hmx.comp measurable_fst).mul (density_slice t)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [NNReal.coe_add,density_add s t hs ht x y]

/-- Exact Chapman–Kolmogorov for the actual probability measures, including time zero. -/
theorem compose (s t : ℝ≥0) : transition t ∘ₖ transition s = transition (s+t) := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [zero_add,transition_zero,Kernel.comp_id]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [add_zero,transition_zero,Kernel.id_comp]
  exact compose_pos s t (pos_iff_ne_zero.mpr hs) (pos_iff_ne_zero.mpr ht)

end BCCK.GasketTransition
