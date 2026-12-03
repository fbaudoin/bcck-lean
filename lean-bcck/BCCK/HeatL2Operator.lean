module

public import BCCK.HeatRows
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

/-! # The literal heat-kernel integral as a genuine L² contraction

At a fixed positive time the heat kernel is nonnegative, symmetric, has row
mass one and a finite uniform upper heat bound. Original L² test functions
need not be in L¹ on the possibly infinite original spatial measure.
The row probability measures and Jensen bound below are constructed from the
actual kernel, then Tonelli gives the actual global norm contraction.
No bounded pointwise covariance or bounded generator is assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace BCCK.HeatL2Operator

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
  (hn : ∀ x y, 0 ≤ K x y) (hmass : ∀ x, (∫ y, K x y ∂μ) = 1)

/-- The actual weighted row measure, rather than an assumed Markov transition law. -/
def rowMeasure (x : X) : Measure X := μ.withDensity (fun y ↦ ENNReal.ofReal (K x y))

include hmass
/-- A unit literal row integral is genuinely integrable. -/
theorem integrable_kernel_row (x : X) : Integrable (K x) μ := by
  by_contra hnot
  have he := hmass x
  rw [integral_undef hnot] at he
  norm_num at he

include hn
/-- The actual lower row integral is exactly one. -/
theorem lintegral_kernel_row (x : X) : (∫⁻ y, ENNReal.ofReal (K x y) ∂μ) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kernel_row μ K hmass x)
    (Filter.Eventually.of_forall (hn x)), hmass x]
  norm_num

/-- Every weighted row is an actual probability measure on the original spatial points. -/
theorem row_probability (x : X) : IsProbabilityMeasure (rowMeasure μ K x) := by
  constructor
  rw [rowMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_kernel_row μ K hn hmass x

include hK
omit hn hmass in
/-- The original kernel is jointly measurable, so each probability density is measurable. -/
theorem measurable_density (x : X) : Measurable (fun y ↦ ENNReal.ofReal (K x y)) :=
  (hK.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

omit hmass in
/-- The row expectation is exactly the literal kernel integral, for any real integrand. -/
theorem integral_rowMeasure (f : X → ℝ) (x : X) :
    (∫ y, f y ∂rowMeasure μ K x) = ∫ y, K x y * f y ∂μ := by
  rw [rowMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density K hK x) (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (hn x y), smul_eq_mul]

variable (B : ℝ) (hupper : ∀ x y, K x y ≤ B)

include B hupper

omit hK hn hmass in
/-- The actual fixed-time heat bound gives a finite row-density comparison. -/
theorem rowMeasure_le (x : X) : rowMeasure μ K x ≤ ENNReal.ofReal B • μ := by
  rw [rowMeasure, ← withDensity_const]
  exact withDensity_mono
    (Filter.Eventually.of_forall (fun y ↦ ENNReal.ofReal_le_ofReal (hupper x y)))

omit hK hn hmass in
/-- Every original L² function remains L² under each actual weighted heat row. -/
theorem memLp_rowMeasure {f : X → ℝ} (hf : MemLp f 2 μ) (x : X) :
    MemLp f 2 (rowMeasure μ K x) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (rowMeasure_le μ K B hupper x)

/-- Every original L² function has an absolutely convergent literal heat integral at every x. -/
theorem integrable_action_row {f : X → ℝ} (hf : MemLp f 2 μ) (x : X) :
    Integrable (fun y ↦ K x y * f y) μ := by
  have : IsProbabilityMeasure (rowMeasure μ K x) := row_probability μ K hn hmass x
  have hi := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (memLp_rowMeasure μ K B hupper hf x)
  rw [rowMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_density K hK x) (Filter.Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))] at hi
  simpa only [ENNReal.toReal_ofReal (hn x _), smul_eq_mul] using hi

/-- The actual heat integral on original spatial L² classes. -/
def action (f : Lp ℝ 2 μ) (x : X) : ℝ := ∫ y, K x y * f y ∂μ

omit hn hmass B hupper in
/-- The chosen L² representative gives a genuinely measurable heat-integral function. -/
theorem measurable_action [SFinite μ] (f : Lp ℝ 2 μ) : Measurable (action μ K f) := by
  have hm : Measurable (fun q : X × X ↦ K q.1 q.2 * f q.2) :=
    hK.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Jensen's square inequality is derived on the actual constructed row probability measure. -/
theorem action_sq_le (f : Lp ℝ 2 μ) (x : X) :
    action μ K f x ^ 2 ≤ ∫ y, K x y * (f y) ^ 2 ∂μ := by
  have : IsProbabilityMeasure (rowMeasure μ K x) := row_probability μ K hn hmass x
  have hf := memLp_rowMeasure μ K B hupper (Lp.memLp f) x
  have hv := variance_nonneg (f : X → ℝ) (rowMeasure μ K x)
  rw [variance_eq_sub hf] at hv
  simp only [Pi.pow_apply] at hv
  rw [integral_rowMeasure μ K hK hn (fun y ↦ f y ^ 2) x,
    integral_rowMeasure μ K hK hn (f : X → ℝ) x] at hv
  exact sub_nonneg.mp hv


variable [SFinite μ] (hsym : ∀ x y, K x y = K y x)

include hsym
omit B hupper hK [SFinite μ] in
/-- Actual symmetry and row mass one give the original column lower integral one. -/
theorem lintegral_kernel_column (y : X) :
    (∫⁻ x, ENNReal.ofReal (K x y) ∂μ) = 1 := by
  simp_rw [hsym _ y]
  exact lintegral_kernel_row μ K hn hmass y

omit B hupper in
/-- The actual nonnegative square-weighted kernel is integrable on the original product measure. -/
theorem integrable_square_kernel (f : Lp ℝ 2 μ) :
    Integrable (fun q : X × X ↦ K q.1 q.2 * f q.2 ^ 2) (μ.prod μ) := by
  have hm : Measurable (fun q : X × X ↦ K q.1 q.2 * f q.2 ^ 2) :=
    hK.mul (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).pow_const 2)
  have he : (∫⁻ q : X × X, ENNReal.ofReal (K q.1 q.2 * f q.2 ^ 2) ∂μ.prod μ) =
      ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ := by
    rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro y
    simp_rw [ENNReal.ofReal_mul (hn _ y)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_kernel_column μ K hn hmass hsym y, one_mul]
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q ↦ mul_nonneg (hn q.1 q.2) (sq_nonneg _)))).mp
  rw [he, ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
    (Filter.Eventually.of_forall (fun y ↦ sq_nonneg (f y)))]
  exact ENNReal.ofReal_ne_top

omit B hupper in
/-- Integrating the actual square heat action preserves the original square integral exactly. -/
theorem integral_square_action (f : Lp ℝ 2 μ) :
    (∫ x, ∫ y, K x y * f y ^ 2 ∂μ ∂μ) = ∫ y, f y ^ 2 ∂μ := by
  rw [integral_integral_swap (f := fun x y ↦ K x y * f y ^ 2)
    (integrable_square_kernel μ K hK hn hmass hsym f)]
  apply integral_congr_ae
  filter_upwards with y
  rw [integral_mul_const]
  have hc : (∫ x, K x y ∂μ) = 1 := by
    simp_rw [hsym _ y]
    exact hmass y
  rw [hc, one_mul]

/-- The literal heat integral is genuinely L² for every original L² class. -/
theorem memLp_action (f : Lp ℝ 2 μ) : MemLp (action μ K f) 2 μ := by
  have hm := (measurable_action μ K hK f).aestronglyMeasurable (μ := μ)
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (integrable_square_kernel μ K hK hn hmass hsym f).integral_prod_left.mono'
    (hm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact action_sq_le μ K hK hn hmass B hupper f x

omit hsym [SFinite μ] in
/-- Additivity of the actual kernel integral, justified on all original L² inputs. -/
theorem action_add (f g : Lp ℝ 2 μ) : action μ K (f + g) = action μ K f + action μ K g := by
  funext x
  calc
    _ = ∫ y, K x y * f y + K x y * g y ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with y hy
      rw [hy, Pi.add_apply, mul_add]
    _ = _ := integral_add (integrable_action_row μ K hK hn hmass B hupper (Lp.memLp f) x)
      (integrable_action_row μ K hK hn hmass B hupper (Lp.memLp g) x)

omit hK hn hmass B hupper hsym [SFinite μ] in
/-- Scalar linearity of the actual kernel integral on original L² inputs. -/
theorem action_smul (a : ℝ) (f : Lp ℝ 2 μ) : action μ K (a • f) = a • action μ K f := by
  funext x
  calc
    _ = ∫ y, a * (K x y * f y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a f] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := integral_const_mul a _

/-- The actual kernel integral gives a real linear operator on original spatial L². -/
def linearMap : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := (memLp_action μ K hK hn hmass B hupper hsym f).toLp (action μ K f)
  map_add' f g := by
    rw [← MemLp.toLp_add (memLp_action μ K hK hn hmass B hupper hsym f)
      (memLp_action μ K hK hn hmass B hupper hsym g)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (action_add μ K hK hn hmass B hupper f g))
  map_smul' a f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul a (memLp_action μ K hK hn hmass B hupper hsym f)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (action_smul μ K a f))

/-- Its chosen L² representative is the literal kernel integral almost everywhere. -/
theorem linearMap_ae (f : Lp ℝ 2 μ) :
    (linearMap μ K hK hn hmass B hupper hsym f : X → ℝ) =ᵐ[μ] action μ K f :=
  (memLp_action μ K hK hn hmass B hupper hsym f).coeFn_toLp

/-- Jensen and literal column-mass Tonelli prove genuine original L² contraction. -/
theorem norm_linearMap_le (f : Lp ℝ 2 μ) :
    ‖linearMap μ K hK hn hmass B hupper hsym f‖ ≤ ‖f‖ := by
  have hnmap : ‖linearMap μ K hK hn hmass B hupper hsym f‖ ^ 2 =
      ∫ x, action μ K f x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [linearMap_ae μ K hK hn hmass B hupper hsym f] with x hx
    rw [hx, pow_two]
  have hnf : ‖f‖ ^ 2 = ∫ y, f y ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [pow_two]
  have hsq : ‖linearMap μ K hK hn hmass B hupper hsym f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [hnmap, hnf, ← integral_square_action μ K hK hn hmass hsym f]
    apply integral_mono_ae (memLp_action μ K hK hn hmass B hupper hsym f).integrable_sq
      (integrable_square_kernel μ K hK hn hmass hsym f).integral_prod_left
    exact Filter.Eventually.of_forall (action_sq_le μ K hK hn hmass B hupper f)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The continuous original L² heat operator is constructed from the actual contraction proof. -/
def operator : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (linearMap μ K hK hn hmass B hupper hsym).mkContinuous 1
    (fun f ↦ by simpa only [one_mul] using norm_linearMap_le μ K hK hn hmass B hupper hsym f)

/-- The continuous operator still represents the literal kernel integral almost everywhere. -/
theorem operator_ae (f : Lp ℝ 2 μ) :
    (operator μ K hK hn hmass B hupper hsym f : X → ℝ) =ᵐ[μ] action μ K f := by
  simpa only [operator, LinearMap.mkContinuous_apply] using
    linearMap_ae μ K hK hn hmass B hupper hsym f

/-- The constructed continuous heat operator has norm at most one. -/
theorem norm_operator_le : ‖operator μ K hK hn hmass B hupper hsym‖ ≤ 1 := by
  apply (operator μ K hK hn hmass B hupper hsym).opNorm_le_bound zero_le_one
  intro f
  simpa only [operator, LinearMap.mkContinuous_apply, one_mul] using
    norm_linearMap_le μ K hK hn hmass B hupper hsym f

end BCCK.HeatL2Operator

namespace BCCK.HeatL2Operator

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

/-- At every positive time the original heat data construct their genuine spatial L² operator. -/
def atTime (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
    (hsym : ∀ t x y, p t x y = p t y x)
    (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
    (t : ℝ) (ht : 0 < t) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  operator μ (p t)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht)
    (C * t ^ (-r)) (hu t ht) (hsym t)

/-- These constructed positive-time operators are contractions, not supplied semigroup data. -/
theorem norm_atTime_le (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
    (hsym : ∀ t x y, p t x y = p t y x)
    (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
    (t : ℝ) (ht : 0 < t) : ‖atTime μ p hp hn hmass hsym r C hu t ht‖ ≤ 1 :=
  norm_operator_le μ (p t)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht)
    (C * t ^ (-r)) (hu t ht) (hsym t)

/-- The constructed positive-time operator is the original heat-kernel integral in L². -/
theorem atTime_ae (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
    (hsym : ∀ t x y, p t x y = p t y x)
    (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
    (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    (atTime μ p hp hn hmass hsym r C hu t ht f : X → ℝ) =ᵐ[μ]
      (fun x ↦ ∫ y, p t x y * f y ∂μ) :=
  operator_ae μ (p t)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht)
    (C * t ^ (-r)) (hu t ht) (hsym t) f

end BCCK.HeatL2Operator
