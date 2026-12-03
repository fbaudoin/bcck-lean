module

public import BCCK.HeatL2Decay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Vectorwise Laplace resolvent of the actual original heat evolution

The actual heat-kernel evolution is integrated separately on each original L²
vector. Continuity of its nonnegative-time orbits is an explicit open source
adapter, not a supplied resolvent or an operator-norm integration premise.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatLaplaceResolvent

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

local notation "P" => HeatL2Decay.evolution μ p hp hn hmass hsym r C hu

/-- Explicit remaining source C0 adapter for the actual constructed heat family. -/
def OrbitContinuous : Prop :=
  ∀ f : Lp ℝ 2 μ, Continuous (fun t : ℝ≥0 ↦ P (t : ℝ) f)

/-- Literal exponentially weighted original heat orbit. -/
def weighted (f : Lp ℝ 2 μ) (t : ℝ) : Lp ℝ 2 μ := Real.exp (-t) • P t f

/-- The actual identity extension agrees with nonnegative-time truncation. -/
theorem evolution_toNNReal (t : ℝ) : P (t.toNNReal : ℝ) = P t := by
  by_cases ht : 0 ≤ t
  · rw [Real.coe_toNNReal t ht]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    simp only [Real.toNNReal_of_nonpos ht', NNReal.coe_zero, HeatL2Decay.evolution_zero]
    simp only [HeatL2Decay.evolution, dite_eq_right (not_lt.mpr ht')]

/-- The explicit C0 adapter gives actual continuous vector orbits on the identity extension. -/
theorem continuous_orbit (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) : Continuous (fun t : ℝ ↦ P t f) := by
  have he : (fun t : ℝ ↦ P t f) = (fun t : ℝ ↦ P (t.toNNReal : ℝ) f) := by
    funext t
    rw [evolution_toNNReal]
  rw [he]
  exact (hc f).comp continuous_real_toNNReal

/-- Weighted vector measurability follows from C0, without operator-norm measurability. -/
theorem continuous_weighted (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) : Continuous (weighted μ p hp hn hmass hsym r C hu f) :=
  (Real.continuous_exp.comp continuous_neg).smul
    (continuous_orbit μ p hp hn hmass hsym r C hu hc f)

/-- Genuine vectorwise Bochner integrability follows from the exponential contraction envelope. -/
theorem integrable_weighted (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) : IntegrableOn (weighted μ p hp hn hmass hsym r C hu f) (Ioi 0) := by
  apply ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖).mono'
    (continuous_weighted μ p hp hn hmass hsym r C hu hc f).aestronglyMeasurable
  filter_upwards with t
  simp only [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t f) (Real.exp_pos _).le

/-- The resolvent value is the actual vector integral, not an operator-valued integral. -/
def value (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ∫ t in Ioi (0 : ℝ), weighted μ p hp hn hmass hsym r C hu f t

/-- The actual Laplace value is a contraction on every original L² vector. -/
theorem norm_value_le (f : Lp ℝ 2 μ) : ‖value μ p hp hn hmass hsym r C hu f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ‖f‖ := by
      apply norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖)
      filter_upwards with t
      simp only [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (HeatL2Decay.norm_evolution_le μ p hp hn hmass hsym r C hu t f)
        (Real.exp_pos _).le
    _ = ‖f‖ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- Vectorwise integration preserves genuine L² addition. -/
theorem value_add (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f g : Lp ℝ 2 μ) : value μ p hp hn hmass hsym r C hu (f + g) =
      value μ p hp hn hmass hsym r C hu f + value μ p hp hn hmass hsym r C hu g := by
  simp only [value, weighted, map_add, smul_add]
  exact integral_add (integrable_weighted μ p hp hn hmass hsym r C hu hc f)
    (integrable_weighted μ p hp hn hmass hsym r C hu hc g)

/-- Vectorwise integration preserves real scalar multiplication. -/
theorem value_smul (a : ℝ) (f : Lp ℝ 2 μ) :
    value μ p hp hn hmass hsym r C hu (a • f) =
      a • value μ p hp hn hmass hsym r C hu f := by
  simp only [value, weighted, map_smul, smul_comm (Real.exp _) a]
  exact integral_smul a _

/-- Actual continuous linear Laplace resolvent constructed from the original kernel evolution. -/
def operator (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := value μ p hp hn hmass hsym r C hu
      map_add' := value_add μ p hp hn hmass hsym r C hu hc
      map_smul' := by intro a f; exact value_smul μ p hp hn hmass hsym r C hu a f }
    1 (fun f ↦ by
      change ‖value μ p hp hn hmass hsym r C hu f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_value_le μ p hp hn hmass hsym r C hu f)

/-- The constructed CLM has the actual vector integral as its value. -/
theorem operator_apply (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) : operator μ p hp hn hmass hsym r C hu hc f =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) • P t f := rfl

/-- The actual constructed resolvent has operator norm at most one. -/
theorem norm_operator_le (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) :
    ‖operator μ p hp hn hmass hsym r C hu hc‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖value μ p hp hn hmass hsym r C hu f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_value_le μ p hp hn hmass hsym r C hu f

/-- Symmetry of the literal kernel evolution, including its actual identity extension. -/
theorem inner_evolution (t : ℝ) (f g : Lp ℝ 2 μ) :
    inner ℝ (P t f) g = inner ℝ f (P t g) := by
  by_cases ht : 0 < t
  · rw [HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ht]
    exact HeatL2Semigroup.inner_operator μ (p t)
      (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht) (hsym t)
      (C * t ^ (-r)) (hu t ht) f g
  · simp only [HeatL2Decay.evolution, dite_eq_right ht, ContinuousLinearMap.id_apply]

/-- A continuous inner functional commutes with the genuine vector integral. -/
theorem inner_value (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f g : Lp ℝ 2 μ) : inner ℝ f (value μ p hp hn hmass hsym r C hu g) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * inner ℝ f (P t g) := by
  have he := (innerSL ℝ f).integral_comp_comm
    (integrable_weighted μ p hp hn hmass hsym r C hu hc g)
  simpa only [value, weighted, innerSL_apply_apply, inner_smul_right] using he.symm

/-- The actual resolvent is symmetric on the original real L² Hilbert space. -/
theorem inner_operator (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f g : Lp ℝ 2 μ) :
    inner ℝ (operator μ p hp hn hmass hsym r C hu hc f) g =
      inner ℝ f (operator μ p hp hn hmass hsym r C hu hc g) := by
  change inner ℝ (value μ p hp hn hmass hsym r C hu f) g =
    inner ℝ f (value μ p hp hn hmass hsym r C hu g)
  rw [real_inner_comm, inner_value μ p hp hn hmass hsym r C hu hc g f,
    inner_value μ p hp hn hmass hsym r C hu hc f g]
  apply integral_congr_ae
  filter_upwards with t
  rw [← inner_evolution μ p hp hn hmass hsym r C hu t f g, real_inner_comm (P t f) g]

/-- Selfadjointness concerns the constructed bounded resolvent, not the unbounded generator. -/
theorem isSelfAdjoint_operator (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) :
    IsSelfAdjoint (operator μ p hp hn hmass hsym r C hu hc) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (inner_operator μ p hp hn hmass hsym r C hu hc)

variable (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
  Integrable (fun z ↦ p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hCK

/-- Actual CK and symmetry identify every positive-time quadratic form with a half-time square. -/
theorem inner_evolution_self (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    inner ℝ f (P t f) = ‖P (t / 2) f‖ ^ 2 := by
  have hh : 0 < t / 2 := half_pos ht
  have he := HeatL2Decay.norm_sq_eq_doubled_pair μ p hp hn hmass hsym r C hu hCK
    (t / 2) hh f
  have htt : t / 2 + t / 2 = t := by ring
  rw [← HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu (add_pos hh hh)] at he
  rw [htt] at he
  exact he.symm

/-- Positivity follows from genuine semigroup half-time squares under the time integral. -/
theorem inner_operator_nonneg (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) : 0 ≤ inner ℝ f (operator μ p hp hn hmass hsym r C hu hc f) := by
  change 0 ≤ inner ℝ f (value μ p hp hn hmass hsym r C hu f)
  rw [inner_value μ p hp hn hmass hsym r C hu hc f f]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [inner_evolution_self μ p hp hn hmass hsym r C hu hCK t ht f]
  exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Actual bounded resolvent positivity is established from the constructed original heat family. -/
theorem isPositive_operator (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) :
    (operator μ p hp hn hmass hsym r C hu hc).IsPositive := by
  constructor
  · exact inner_operator μ p hp hn hmass hsym r C hu hc
  · intro f
    simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      real_inner_comm] using
      inner_operator_nonneg μ p hp hn hmass hsym r C hu hCK hc f

/-- A zero resolvent quadratic form forces the original vector to vanish by C0 at zero. -/
theorem eq_zero_of_inner_operator_eq_zero
    (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) (f : Lp ℝ 2 μ)
    (hf : inner ℝ f (operator μ p hp hn hmass hsym r C hu hc f) = 0) : f = 0 := by
  let g : ℝ → ℝ := fun t ↦ inner ℝ f (weighted μ p hp hn hmass hsym r C hu f t)
  have hg : Continuous g := continuous_const.inner
    (continuous_weighted μ p hp hn hmass hsym r C hu hc f)
  have hi : IntegrableOn g (Ioi 0) := (innerSL ℝ f).integrable_comp
    (integrable_weighted μ p hp hn hmass hsym r C hu hc f)
  have he : (∫ t in Ioi (0 : ℝ), g t) = 0 := by
    have hh := (innerSL ℝ f).integral_comp_comm
      (integrable_weighted μ p hp hn hmass hsym r C hu hc f)
    simp only [innerSL_apply_apply] at hh
    change (∫ t in Ioi (0 : ℝ), g t) = inner ℝ f (value μ p hp hn hmass hsym r C hu f) at hh
    change inner ℝ f (value μ p hp hn hmass hsym r C hu f) = 0 at hf
    exact hh.trans hf
  have hn' : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [g, weighted]
    rw [inner_smul_right, inner_evolution_self μ p hp hn hmass hsym r C hu hCK t ht f]
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn' hi).mp he
  have ho := Measure.eqOn_open_of_ae_eq hz isOpen_Ioi hg.continuousOn continuous_const.continuousOn
  have hzero := ho.closure hg continuous_const
    (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact le_rfl)
  have hnorm : ‖f‖ ^ 2 = 0 := by
    simpa only [g, weighted, neg_zero, Real.exp_zero, HeatL2Decay.evolution_zero,
      ContinuousLinearMap.id_apply, one_smul, real_inner_self_eq_norm_sq, Pi.zero_apply] using hzero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- The actual resolvent quadratic form is strictly positive on every nonzero vector. -/
theorem inner_operator_pos (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) (hf : f ≠ 0) :
    0 < inner ℝ f (operator μ p hp hn hmass hsym r C hu hc f) := by
  exact lt_of_le_of_ne (inner_operator_nonneg μ p hp hn hmass hsym r C hu hCK hc f)
    (Ne.symm (fun he ↦ hf
      (eq_zero_of_inner_operator_eq_zero μ p hp hn hmass hsym r C hu hCK hc f he)))

/-- Injectivity is derived for the actual resolvent without a uniform positive lower bound. -/
theorem injective_operator (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) :
    Function.Injective (operator μ p hp hn hmass hsym r C hu hc) := by
  intro f g he
  have hh : operator μ p hp hn hmass hsym r C hu hc (f - g) = 0 := by
    rw [map_sub, he, sub_self]
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_operator_eq_zero μ p hp hn hmass hsym r C hu hCK hc (f - g)
  rw [hh, inner_zero_right]


/-- Strict positivity makes the actual resolvent range dense in original L². -/
theorem denseRange_operator (hc : OrbitContinuous μ p hp hn hmass hsym r C hu) :
    DenseRange (operator μ p hp hn hmass hsym r C hu hc) := by
  let R := operator μ p hp hn hmass hsym r C hu hc
  have ho : R.rangeᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have hz := hf (R f) ⟨f, rfl⟩
    apply eq_zero_of_inner_operator_eq_zero μ p hp hn hmass hsym r C hu hCK hc f
    rw [real_inner_comm]
    exact hz
  change Dense (R.range : Set (Lp ℝ 2 μ))
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr ho)

omit hCK in
/-- The resolvent quadratic form is bounded above by the original squared norm. -/
theorem inner_operator_le (hc : OrbitContinuous μ p hp hn hmass hsym r C hu)
    (f : Lp ℝ 2 μ) :
    inner ℝ f (operator μ p hp hn hmass hsym r C hu hc f) ≤ ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖f‖ * ‖operator μ p hp hn hmass hsym r C hu hc f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_left
      (norm_value_le μ p hp hn hmass hsym r C hu f) (norm_nonneg _)
    _ = _ := (pow_two _).symm

end BCCK.HeatLaplaceResolvent
