module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Actual heat multiplication for an unbounded nonnegative spectral parameter

The measurable function `spectrum` has no uniform upper bound. At nonnegative
real time, multiplication by `exp(-t * spectrum)` is nevertheless an actual L²
contraction. This constructs the evolution on its actual multiplication model;
it does not claim a spectral representation for the source Dirichlet generator.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace

noncomputable section

namespace BCCK.UnboundedSpectralHeat

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- Actual nonnegative-time heat multiplier, without a bound on the spectral parameter. -/
def weight (spectrum : Y → ℝ) (t : ℝ≥0) (y : Y) : ℝ :=
  Real.exp (-((t : ℝ) * spectrum y))

omit [MeasurableSpace Y] in
/-- The heat multiplier lies in `(0,1]` for a nonnegative spectral parameter. -/
theorem weight_bounds (spectrum : Y → ℝ) (hn : ∀ y, 0 ≤ spectrum y) (t : ℝ≥0) (y : Y) :
    0 < weight spectrum t y ∧ weight spectrum t y ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg t.property (hn y)))

omit [MeasurableSpace Y] in
/-- Pointwise contraction of actual functions before passing to L² equivalence classes. -/
theorem norm_weight_mul_le (spectrum : Y → ℝ) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (f : Y → ℝ) (y : Y) : ‖weight spectrum t y * f y‖ ≤ ‖f y‖ := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_bounds spectrum hn t y).1]
  exact (mul_le_mul_of_nonneg_right (weight_bounds spectrum hn t y).2 (norm_nonneg _)).trans_eq
    (one_mul _)

/-- A measurable, possibly unbounded spectral parameter gives actual square-integrable heat rows. -/
theorem memLp (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) {f : Y → ℝ} (hf : MemLp f 2 ν) :
    MemLp (fun y ↦ weight spectrum t y * f y) 2 ν := by
  apply hf.mono
  · exact (((measurable_const.mul hm).neg.exp).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · exact Eventually.of_forall (norm_weight_mul_le spectrum hn t f)

/-- Actual L² evolution obtained from the heat-weighted representative. -/
def evolve (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (f : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp ν spectrum hm hn t (Lp.memLp f)).toLp (fun y ↦ weight spectrum t y * f y)

/-- The constructed L² element has the stated multiplication representative almost everywhere. -/
theorem coeFn_evolve (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (f : Lp ℝ 2 ν) :
    evolve ν spectrum hm hn t f =ᵐ[ν] (fun y ↦ weight spectrum t y * f y) :=
  MemLp.coeFn_toLp _

/-- Norm contraction in the original spectral L² space. -/
theorem norm_evolve_le (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (f : Lp ℝ 2 ν) : ‖evolve ν spectrum hm hn t f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_evolve ν spectrum hm hn t f] with y hy
  rw [hy]
  exact norm_weight_mul_le spectrum hn t f y

/-- Addition is respected after passage to L² equivalence classes. -/
theorem evolve_add (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (f g : Lp ℝ 2 ν) :
    evolve ν spectrum hm hn t (f + g) =
      evolve ν spectrum hm hn t f + evolve ν spectrum hm hn t g := by
  apply Lp.ext
  filter_upwards [coeFn_evolve ν spectrum hm hn t (f + g),
    coeFn_evolve ν spectrum hm hn t f, coeFn_evolve ν spectrum hm hn t g,
    Lp.coeFn_add f g, Lp.coeFn_add (evolve ν spectrum hm hn t f) (evolve ν spectrum hm hn t g)]
    with y hfg hf hg hplus hsum
  rw [hfg, hsum, hplus]
  simp only [Pi.add_apply]
  rw [hf, hg]
  ring

/-- Real scalar multiplication is respected on actual L² classes. -/
theorem evolve_smul (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (a : ℝ) (f : Lp ℝ 2 ν) :
    evolve ν spectrum hm hn t (a • f) = a • evolve ν spectrum hm hn t f := by
  apply Lp.ext
  filter_upwards [coeFn_evolve ν spectrum hm hn t (a • f), coeFn_evolve ν spectrum hm hn t f,
    Lp.coeFn_smul a f, Lp.coeFn_smul a (evolve ν spectrum hm hn t f)]
    with y haf hf hsmul hout
  rw [haf, hout, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf]
  ring

/-- The actual bounded heat operator, without a bounded generator premise. -/
def heat (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  ({ toFun := evolve ν spectrum hm hn t
     map_add' := evolve_add ν spectrum hm hn t
     map_smul' := evolve_smul ν spectrum hm hn t } : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν).mkContinuous 1
      (fun f ↦ by
        change ‖evolve ν spectrum hm hn t f‖ ≤ 1 * ‖f‖
        simpa only [one_mul] using norm_evolve_le ν spectrum hm hn t f)

/-- The continuous linear operator is exactly the constructed multiplication evolution. -/
theorem heat_apply (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) (f : Lp ℝ 2 ν) : heat ν spectrum hm hn t f = evolve ν spectrum hm hn t f :=
  rfl

/-- Every actual heat operator is a contraction. -/
theorem norm_heat_le (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (t : ℝ≥0) : ‖heat ν spectrum hm hn t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul, heat_apply] using norm_evolve_le ν spectrum hm hn t f

/-- The zero-time operator is the actual identity on L². -/
theorem heat_zero (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) :
    heat ν spectrum hm hn 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 ν) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [coeFn_evolve ν spectrum hm hn 0 f] with y hy
  simpa only [heat_apply, weight, NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero,
    one_mul, ContinuousLinearMap.id_apply] using hy

/-- Multiplication of the heat weights gives the exact semigroup law. -/
theorem heat_add (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (s t : ℝ≥0) :
    heat ν spectrum hm hn (s + t) = (heat ν spectrum hm hn s).comp (heat ν spectrum hm hn t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [coeFn_evolve ν spectrum hm hn (s + t) f,
    coeFn_evolve ν spectrum hm hn s (evolve ν spectrum hm hn t f),
    coeFn_evolve ν spectrum hm hn t f] with y hst hs ht
  change evolve ν spectrum hm hn (s + t) f y =
    evolve ν spectrum hm hn s (evolve ν spectrum hm hn t f) y
  rw [hst, hs, ht]
  simp only [weight, NNReal.coe_add]
  rw [show -(((s : ℝ) + t) * spectrum y) =
      -((s : ℝ) * spectrum y) + -((t : ℝ) * spectrum y) by ring,
    Real.exp_add]
  ring

/-- Actual L² squared distance is the integral of the squared multiplier difference. -/
theorem norm_sq_difference (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (s t : ℝ≥0) (f : Lp ℝ 2 ν) :
    ‖evolve ν spectrum hm hn t f - evolve ν spectrum hm hn s f‖ ^ 2 =
      ∫ y, ((weight spectrum t y - weight spectrum s y) * f y) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_evolve ν spectrum hm hn t f, coeFn_evolve ν spectrum hm hn s f,
    Lp.coeFn_sub (evolve ν spectrum hm hn t f) (evolve ν spectrum hm hn s f)] with y ht hs hsub
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hsub]
  simp only [Pi.sub_apply]
  rw [ht, hs]
  ring

omit [MeasurableSpace Y] in
/-- Unit-interval multipliers give an integrable squared-distance majorant. -/
private theorem multiplier_difference_sq_le (a b z : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) : ((a - b) * z) ^ 2 ≤ z ^ 2 := by
  have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (a - b) ^ 2 ≤ 1 := by nlinarith [sq_abs (a - b)]
  calc
    ((a - b) * z) ^ 2 = (a - b) ^ 2 * z ^ 2 := by ring
    _ ≤ 1 * z ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg z)
    _ = z ^ 2 := one_mul _

/-- The actual orbit of every L² vector is continuous for all nonnegative times. -/
theorem continuous_orbit (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) :
    Continuous (fun t : ℝ≥0 ↦ heat ν spectrum hm hn t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hI : ContinuousAt (fun t : ℝ≥0 ↦
      ∫ y, ((weight spectrum t y - weight spectrum s y) * f y) ^ 2 ∂ν) s := by
    apply continuousAt_of_dominated (bound := fun y ↦ (f y) ^ 2)
    · apply Eventually.of_forall
      intro t
      exact ((((measurable_const.mul hm).neg.exp).sub
        ((measurable_const.mul hm).neg.exp)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable f)).pow 2
    · apply Eventually.of_forall
      intro t
      apply Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact multiplier_difference_sq_le _ _ _ (weight_bounds spectrum hn t y).1.le
        (weight_bounds spectrum hn t y).2 (weight_bounds spectrum hn s y).1.le
        (weight_bounds spectrum hn s y).2
    · exact (Lp.memLp f).integrable_sq
    · apply Eventually.of_forall
      intro y
      dsimp only [weight]
      fun_prop
  have hsq : Tendsto (fun t : ℝ≥0 ↦
      ‖evolve ν spectrum hm hn t f - evolve ν spectrum hm hn s f‖ ^ 2) (𝓝 s) (𝓝 0) := by
    simpa only [norm_sq_difference, sub_self, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      integral_zero] using hI.tendsto
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa only [Function.comp_def, heat_apply, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero]
    using hnorm

/-- The actual L² component supported on zero spectral frequency. -/
def zeroPart (spectrum : Y → ℝ) (hm : Measurable spectrum) (f : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (MemLp.indicator (measurableSet_eq_fun hm measurable_const).nullMeasurableSet
    (Lp.memLp f)).toLp ({y | spectrum y = 0}.indicator f)

/-- The zero-frequency component is the literal measurable-set indicator representative. -/
theorem coeFn_zeroPart (spectrum : Y → ℝ) (hm : Measurable spectrum) (f : Lp ℝ 2 ν) :
    zeroPart ν spectrum hm f =ᵐ[ν] {y | spectrum y = 0}.indicator f :=
  MemLp.coeFn_toLp _

/-- Zero-frequency restriction is a contraction. -/
theorem norm_zeroPart_le (spectrum : Y → ℝ) (hm : Measurable spectrum) (f : Lp ℝ 2 ν) :
    ‖zeroPart ν spectrum hm f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_zeroPart ν spectrum hm f] with y hy
  rw [hy]
  by_cases hz : spectrum y = 0 <;> simp [hz]

/-- Zero-frequency restriction is genuinely idempotent on L² classes. -/
theorem zeroPart_idempotent (spectrum : Y → ℝ) (hm : Measurable spectrum) (f : Lp ℝ 2 ν) :
    zeroPart ν spectrum hm (zeroPart ν spectrum hm f) = zeroPart ν spectrum hm f := by
  apply Lp.ext
  filter_upwards [coeFn_zeroPart ν spectrum hm (zeroPart ν spectrum hm f),
    coeFn_zeroPart ν spectrum hm f] with y hpp hp
  rw [hpp]
  by_cases hz : spectrum y = 0
  · simp [hz]
  · simp [hz, hp]

/-- Every zero-frequency component is fixed by every nonnegative heat time. -/
theorem heat_zeroPart (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (t : ℝ≥0) (f : Lp ℝ 2 ν) :
    heat ν spectrum hm hn t (zeroPart ν spectrum hm f) = zeroPart ν spectrum hm f := by
  apply Lp.ext
  filter_upwards [coeFn_evolve ν spectrum hm hn t (zeroPart ν spectrum hm f),
    coeFn_zeroPart ν spectrum hm f] with y ht hp
  change evolve ν spectrum hm hn t (zeroPart ν spectrum hm f) y = zeroPart ν spectrum hm f y
  rw [ht, hp]
  by_cases hz : spectrum y = 0 <;> simp [weight, hz]

/-- Squared distance to the zero-frequency component is a genuine integral. -/
theorem norm_sq_sub_zeroPart (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (t : ℝ≥0) (f : Lp ℝ 2 ν) :
    ‖evolve ν spectrum hm hn t f - zeroPart ν spectrum hm f‖ ^ 2 =
      ∫ y, (weight spectrum t y * f y - {z | spectrum z = 0}.indicator f y) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_evolve ν spectrum hm hn t f, coeFn_zeroPart ν spectrum hm f,
    Lp.coeFn_sub (evolve ν spectrum hm hn t f) (zeroPart ν spectrum hm f)] with y ht hp hsub
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hsub]
  simp only [Pi.sub_apply]
  rw [ht, hp]

/-- Long-time strong convergence retains exactly zero frequency, without a spectral gap. -/
theorem heat_tendsto_zeroPart (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) :
    Tendsto (fun t : ℝ≥0 ↦ heat ν spectrum hm hn t f) atTop (𝓝 (zeroPart ν spectrum hm f)) := by
  have hmeas : MemLp ({y | spectrum y = 0}.indicator f) 2 ν :=
    MemLp.indicator (measurableSet_eq_fun hm measurable_const).nullMeasurableSet (Lp.memLp f)
  have hI : Tendsto (fun t : ℝ≥0 ↦
      ∫ y, (weight spectrum t y * f y - {z | spectrum z = 0}.indicator f y) ^ 2 ∂ν)
      atTop (𝓝 (∫ _y : Y, (0 : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y ↦ (f y) ^ 2)
    · apply Eventually.of_forall
      intro t
      exact ((memLp ν spectrum hm hn t (Lp.memLp f)).sub hmeas).aestronglyMeasurable.pow 2
    · apply Eventually.of_forall
      intro t
      apply Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hz : spectrum y = 0
      · simpa [weight, hz] using sq_nonneg (f y)
      · have h := multiplier_difference_sq_le (weight spectrum t y) 0 (f y)
          (weight_bounds spectrum hn t y).1.le (weight_bounds spectrum hn t y).2
          le_rfl zero_le_one
        simpa [hz] using h
    · exact (Lp.memLp f).integrable_sq
    · apply Eventually.of_forall
      intro y
      by_cases hz : spectrum y = 0
      · simp [weight, hz]
      · have hpos : 0 < spectrum y := (hn y).lt_of_ne (Ne.symm hz)
        have htime : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
          NNReal.tendsto_coe_atTop.mpr tendsto_id
        have hw : Tendsto (fun t : ℝ≥0 ↦ weight spectrum t y) atTop (𝓝 0) := by
          simpa only [weight, Function.comp_def, mul_comm] using
            Real.tendsto_exp_neg_atTop_nhds_zero.comp (htime.const_mul_atTop hpos)
        simpa [hz] using (hw.mul_const (f y)).pow 2
  have hsq : Tendsto (fun t : ℝ≥0 ↦
      ‖evolve ν spectrum hm hn t f - zeroPart ν spectrum hm f‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_sq_sub_zeroPart, integral_zero] using hI
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  simpa only [Function.comp_def, heat_apply, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hnorm

/-- The zero-frequency component is orthogonal to every complementary component. -/
theorem inner_zeroPart_complement (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (f g : Lp ℝ 2 ν) : ⟪zeroPart ν spectrum hm f, g - zeroPart ν spectrum hm g⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [coeFn_zeroPart ν spectrum hm f, coeFn_zeroPart ν spectrum hm g,
    Lp.coeFn_sub g (zeroPart ν spectrum hm g)] with y hf hg hsub
  rw [hf, hsub]
  simp only [Pi.sub_apply]
  rw [hg]
  by_cases hz : spectrum y = 0 <;> simp [hz]

/-- Almost-everywhere positive frequencies have no nonzero zero-frequency component. -/
theorem zeroPart_eq_zero (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hpos : ∀ᵐ y ∂ν, 0 < spectrum y) (f : Lp ℝ 2 ν) : zeroPart ν spectrum hm f = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_zeroPart ν spectrum hm f, hpos, Lp.coeFn_zero (ℝ) 2 ν]
    with y hp hy hzero
  rw [hp, hzero]
  simp [ne_of_gt hy]

/-- Without a uniform positive gap, strictly positive a.e. frequencies still give strong decay. -/
theorem heat_tendsto_zero (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (hpos : ∀ᵐ y ∂ν, 0 < spectrum y) (f : Lp ℝ 2 ν) :
    Tendsto (fun t : ℝ≥0 ↦ heat ν spectrum hm hn t f) atTop (𝓝 0) := by
  simpa only [zeroPart_eq_zero ν spectrum hm hpos f] using
    heat_tendsto_zeroPart ν spectrum hm hn f

end BCCK.UnboundedSpectralHeat
