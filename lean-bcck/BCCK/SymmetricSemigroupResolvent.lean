module

public import BCCK.SourceSemigroupKernelSymmetry
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Actual vectorwise resolvent of a symmetric C0 contraction semigroup

The literal exponentially weighted vector integral constructs the resolvent CLM.
Its contraction, symmetry and positivity follow from actual vector integrability
and half-time semigroup squares. C0 with identity at zero gives strict quadratic
positivity, injectivity and dense range, with no uniform lower bound. Only the
genuine bounded time operators are used; no operator-norm Bochner hypothesis,
supplied resolvent or bounded original generator occurs.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SymmetricSemigroupResolvent
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
local notation "E" => SourceSemigroupKernelSymmetry.extend T

def weighted (f : H) (t : ℝ) : H := Real.exp (-t) • E t f

include hc in
omit [CompleteSpace H] in
theorem continuous_weighted (f : H) : Continuous (weighted T f) :=
  (Real.continuous_exp.comp continuous_neg).smul
    (SourceSemigroupKernelSymmetry.continuous_extend T hc f)

include hc hcon in
omit [CompleteSpace H] in
theorem integrable_weighted (f : H) : IntegrableOn (weighted T f) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖).mono'
    (continuous_weighted T hc f).aestronglyMeasurable
  filter_upwards with t
  simp only [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hcon t.toNNReal f) (Real.exp_pos _).le

def value (f : H) : H := ∫ t in Ioi (0 : ℝ), weighted T f t

include hcon in
omit [CompleteSpace H] in
theorem norm_value_le (f : H) : ‖value T f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ‖f‖ := by
      apply norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖)
      filter_upwards with t
      simp only [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hcon t.toNNReal f) (Real.exp_pos _).le
    _ = ‖f‖ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

include hc hcon in
omit [CompleteSpace H] in
theorem value_add (f g : H) : value T (f+g) = value T f + value T g := by
  simp only [value, weighted, map_add, smul_add]
  exact integral_add (integrable_weighted T hc hcon f) (integrable_weighted T hc hcon g)

omit [CompleteSpace H] in
theorem value_smul (a : ℝ) (f : H) : value T (a • f) = a • value T f := by
  simp only [value, weighted, map_smul, smul_comm (Real.exp _) a]
  exact integral_smul a _

def operator : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := value T
      map_add' := value_add T hc hcon
      map_smul' := by intro a f; exact value_smul T a f }
    1 (fun f ↦ by
      change ‖value T f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_value_le T hcon f)

omit [CompleteSpace H] in
theorem operator_apply (f : H) : operator T hc hcon f =
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) • E t f := rfl

omit [CompleteSpace H] in
theorem norm_operator_le : ‖operator T hc hcon‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖value T f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_value_le T hcon f

include hc hcon in
theorem inner_value (f g : H) : inner ℝ f (value T g) =
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * inner ℝ f (E t g) := by
  have he := (innerSL ℝ f).integral_comp_comm (integrable_weighted T hc hcon g)
  simpa only [value, weighted, innerSL_apply_apply, inner_smul_right] using he.symm

variable (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
include hsym in
theorem inner_operator (f g : H) :
    inner ℝ (operator T hc hcon f) g = inner ℝ f (operator T hc hcon g) := by
  change inner ℝ (value T f) g = inner ℝ f (value T g)
  rw [real_inner_comm, inner_value T hc hcon g f, inner_value T hc hcon f g]
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [SourceSemigroupKernelSymmetry.extend]
  rw [← hsym t.toNNReal f g, real_inner_comm (T t.toNNReal f) g]

include hsym in
theorem isSelfAdjoint_operator : IsSelfAdjoint (operator T hc hcon) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (inner_operator T hc hcon hsym)

variable (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
include hsym hadd in
omit [CompleteSpace H] in
theorem inner_evolution_self (t : ℝ) (ht : 0 < t) (f : H) :
    inner ℝ f (E t f) = ‖E (t/2) f‖ ^ 2 := by
  have hh : 0 ≤ t/2 := (half_pos ht).le
  have he := SourceSemigroupKernelSymmetry.extend_comp T hadd (t/2) (t/2) hh hh
  have htt : t/2+t/2 = t := by ring
  rw [htt] at he
  have hs := hsym (t/2).toNNReal f (E (t/2) f)
  change inner ℝ (E (t/2) f) (E (t/2) f) = inner ℝ f (E (t/2) (E (t/2) f)) at hs
  rw [real_inner_self_eq_norm_sq] at hs
  exact (congrArg (fun A : H →L[ℝ] H ↦ inner ℝ f (A f)) he).symm.trans hs.symm

include hsym hadd in
theorem inner_operator_nonneg (f : H) : 0 ≤ inner ℝ f (operator T hc hcon f) := by
  change 0 ≤ inner ℝ f (value T f)
  rw [inner_value T hc hcon f f]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [inner_evolution_self T hsym hadd t ht f]
  exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

include hsym hadd in
theorem isPositive_operator : (operator T hc hcon).IsPositive := by
  constructor
  · exact inner_operator T hc hcon hsym
  · intro f
    simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm] using
      inner_operator_nonneg T hc hcon hsym hadd f

include hsym hadd hzero in
theorem eq_zero_of_inner_operator_eq_zero (f : H)
    (hf : inner ℝ f (operator T hc hcon f) = 0) : f = 0 := by
  let g : ℝ → ℝ := fun t ↦ inner ℝ f (weighted T f t)
  have hg : Continuous g := continuous_const.inner (continuous_weighted T hc f)
  have hi : IntegrableOn g (Ioi 0) := (innerSL ℝ f).integrable_comp (integrable_weighted T hc hcon f)
  have he : (∫ t in Ioi (0 : ℝ), g t) = 0 := by
    have hh := (innerSL ℝ f).integral_comp_comm (integrable_weighted T hc hcon f)
    simp only [innerSL_apply_apply] at hh
    change (∫ t in Ioi (0 : ℝ), g t) = inner ℝ f (value T f) at hh
    change inner ℝ f (value T f) = 0 at hf
    exact hh.trans hf
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [g, weighted]
    rw [inner_smul_right, inner_evolution_self T hsym hadd t ht f]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
  have ho := Measure.eqOn_open_of_ae_eq hz isOpen_Ioi hg.continuousOn continuous_const.continuousOn
  have hzero' := ho.closure hg continuous_const
    (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact (le_rfl : (0 : ℝ) ≤ 0))
  have hE0 : E 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using hzero
  have hnorm : ‖f‖ ^ 2 = 0 := by
    simpa only [g, weighted, neg_zero, Real.exp_zero, hE0,
      ContinuousLinearMap.id_apply, one_smul, real_inner_self_eq_norm_sq, Pi.zero_apply] using hzero'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

include hsym hadd hzero in
theorem inner_operator_pos (f : H) (hf : f ≠ 0) : 0 < inner ℝ f (operator T hc hcon f) :=
  lt_of_le_of_ne (inner_operator_nonneg T hc hcon hsym hadd f)
    (Ne.symm (fun he ↦ hf (eq_zero_of_inner_operator_eq_zero T hc hcon hsym hadd hzero f he)))

include hsym hadd hzero in
theorem injective_operator : Function.Injective (operator T hc hcon) := by
  intro f g he
  have hh : operator T hc hcon (f-g) = 0 := by rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_operator_eq_zero T hc hcon hsym hadd hzero (f-g)
  rw [hh, inner_zero_right]

include hsym hadd hzero in
theorem denseRange_operator : DenseRange (operator T hc hcon) := by
  let R := operator T hc hcon
  have ho : R.rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have hz := hf (R f) ⟨f, rfl⟩
    apply eq_zero_of_inner_operator_eq_zero T hc hcon hsym hadd hzero f
    rw [real_inner_comm]
    exact hz
  change Dense (R.range : Set H)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr ho)

omit [CompleteSpace H] in
theorem inner_operator_le (f : H) : inner ℝ f (operator T hc hcon f) ≤ ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖f‖ * ‖operator T hc hcon f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_left (norm_value_le T hcon f) (norm_nonneg _)
    _ = _ := (pow_two _).symm

end BCCK.SymmetricSemigroupResolvent
