module

public import BCCK.HeatL2Semigroup
public import BCCK.DenseDecay
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Actual long-time decay of the original L² heat operators

The source's all-scale heat bound yields an exact dense-test norm estimate
through the constructed selfadjoint operators and their literal CK composition.
Density then proves strong decay on every original L² vector. No recurrence,
spectral gap, bounded generator or supplied decay/semigroup premise occurs.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section

namespace BCCK.HeatL2Decay

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

/-- The actual positive-time operator family, extended by identity at nonpositive times. -/
def evolution (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  if ht : 0 < t then HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht
  else ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)

/-- Positive-time evolution is precisely the previously constructed literal heat operator. -/
theorem evolution_of_pos {t : ℝ} (ht : 0 < t) :
    evolution μ p hp hn hmass hsym r C hu t =
      HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht := by
  simp only [evolution, dite_eq_left ht]

/-- Time zero is the exact original identity; this definition alone makes no C0 assertion. -/
@[simp] theorem evolution_zero :
    evolution μ p hp hn hmass hsym r C hu 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
  simp only [evolution, lt_self_iff_false, dite_false]

/-- The actual extended family contracts every original L² vector. -/
theorem norm_evolution_le (t : ℝ) (f : Lp ℝ 2 μ) :
    ‖evolution μ p hp hn hmass hsym r C hu t f‖ ≤ ‖f‖ := by
  by_cases ht : 0 < t
  · rw [evolution_of_pos μ p hp hn hmass hsym r C hu ht]
    calc
      _ ≤ ‖HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht‖ * ‖f‖ :=
        (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht).le_opNorm f
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (HeatL2Operator.norm_atTime_le μ p hp hn hmass hsym r C hu t ht) (norm_nonneg f)
      _ = _ := one_mul _
  · simp only [evolution, dite_eq_right ht, ContinuousLinearMap.id_apply, le_refl]

include hn hu
omit [SFinite μ] in
/-- The literal heat bound controls actual L¹ test heat integrals at every point. -/
theorem norm_action_le_oneNorm (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (x : X) :
    ‖HeatL2Operator.action μ (p t) f x‖ ≤ C * t ^ (-r) * lpNorm (f : X → ℝ) 1 μ := by
  have he := norm_integral_le_of_norm_le (hf.norm.const_mul (C * t ^ (-r)))
    (show ∀ᵐ y ∂μ, ‖p t x y * f y‖ ≤ (C * t ^ (-r)) * ‖f y‖ from by
      filter_upwards with y
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
      exact mul_le_mul_of_nonneg_right (hu t ht x y) (norm_nonneg _))
  simpa only [HeatL2Operator.action, integral_const_mul,
    ← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable] using he

variable (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
  Integrable (fun z ↦ p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hp hn hmass hsym hu hCK

/-- The identity extension preserves the genuine semigroup law at every nonnegative time. -/
theorem evolution_comp (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (evolution μ p hp hn hmass hsym r C hu s).comp
        (evolution μ p hp hn hmass hsym r C hu t) =
      evolution μ p hp hn hmass hsym r C hu (s + t) := by
  by_cases hs₀ : s = 0
  · subst s
    simp only [evolution_zero, ContinuousLinearMap.id_comp, zero_add]
  by_cases ht₀ : t = 0
  · subst t
    simp only [evolution_zero, ContinuousLinearMap.comp_id, add_zero]
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs₀)
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht₀)
  rw [evolution_of_pos μ p hp hn hmass hsym r C hu hs',
    evolution_of_pos μ p hp hn hmass hsym r C hu ht',
    evolution_of_pos μ p hp hn hmass hsym r C hu (add_pos hs' ht')]
  exact HeatL2Semigroup.atTime_comp μ p hp hn hmass hsym hCK r C hu s t hs' ht'

/-- Literal selfadjointness and actual CK composition give the exact doubled-time norm pairing. -/
theorem norm_sq_eq_doubled_pair (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    ‖evolution μ p hp hn hmass hsym r C hu t f‖ ^ 2 =
      inner ℝ f (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu (t + t) (add_pos ht ht) f) := by
  rw [evolution_of_pos μ p hp hn hmass hsym r C hu ht,
    ← real_inner_self_eq_norm_sq]
  have he := HeatL2Semigroup.inner_operator μ (p t)
    (hp.comp (measurable_const.prodMk measurable_id)) (hn t ht) (hmass t ht) (hsym t)
    (C * t ^ (-r)) (hu t ht) f
    (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht f)
  change inner ℝ (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht f)
    (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht f) =
      inner ℝ f _ at he
  rw [he]
  have hc := congrArg (fun T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ T f)
    (HeatL2Semigroup.atTime_comp μ p hp hn hmass hsym hCK r C hu t t ht ht)
  exact congrArg (fun v : Lp ℝ 2 μ ↦ inner ℝ f v) hc

/-- The exact source doubled-time heat bound controls dense integrable tests in original L². -/
theorem norm_sq_le (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ)
    (hf : Integrable (f : X → ℝ) μ) :
    ‖evolution μ p hp hn hmass hsym r C hu t f‖ ^ 2 ≤
      C * (2 * t) ^ (-r) * lpNorm (f : X → ℝ) 1 μ ^ 2 := by
  rw [norm_sq_eq_doubled_pair μ p hp hn hmass hsym r C hu hCK t ht f,
    PAM.L2Pairing.inner_eq_integral_mul]
  let T := HeatL2Operator.atTime μ p hp hn hmass hsym r C hu (t + t) (add_pos ht ht)
  have he := integral_mono_ae (PAM.L2Pairing.integrable_mul f (T f))
    (hf.norm.mul_const (C * (t + t) ^ (-r) * lpNorm (f : X → ℝ) 1 μ))
    (show ∀ᵐ x ∂μ, f x * T f x ≤
      ‖f x‖ * (C * (t + t) ^ (-r) * lpNorm (f : X → ℝ) 1 μ) from by
      filter_upwards [HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu
        (t + t) (add_pos ht ht) f] with x hx
      have hb := norm_action_le_oneNorm μ p hn r C hu (t + t) (add_pos ht ht) f hf x
      have hb' : ‖T f x‖ ≤ C * (t + t) ^ (-r) * lpNorm (f : X → ℝ) 1 μ := by
        dsimp only [T]
        rw [hx]
        exact hb
      calc
        _ ≤ ‖f x * T f x‖ := le_abs_self _
        _ = ‖f x‖ * ‖T f x‖ := norm_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
  rw [integral_mul_const, ← lpNorm_one_eq_integral_norm hf.aestronglyMeasurable] at he
  have htwo : t + t = 2 * t := by ring
  rw [htwo] at he
  simpa only [T, htwo, pow_two, mul_assoc, mul_comm, mul_left_comm] using he

/-- Actual dense original L¹∩L² tests decay strongly as time tends to infinity. -/
theorem tendsto_zero_integrable (hr : 0 < r) (f : Lp ℝ 2 μ)
    (hf : Integrable (f : X → ℝ) μ) :
    Tendsto (fun t : ℝ ↦ evolution μ p hp hn hmass hsym r C hu t f) atTop (𝓝 0) := by
  let A := C * 2 ^ (-r) * lpNorm (f : X → ℝ) 1 μ ^ 2
  have hb : ∀ᶠ t : ℝ in atTop,
      ‖evolution μ p hp hn hmass hsym r C hu t f‖ ^ 2 ≤ A * t ^ (-r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have he := norm_sq_le μ p hp hn hmass hsym r C hu hCK t ht f hf
    rw [Real.mul_rpow (by norm_num) ht.le] at he
    simpa only [A, mul_assoc, mul_comm, mul_left_comm] using he
  have hsq : Tendsto
      (fun t : ℝ ↦ ‖evolution μ p hp hn hmass hsym r C hu t f‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun t ↦ sq_nonneg _)) hb
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hr).const_mul A)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using hsqrt

/-- Proven original L² density and contraction extend actual heat decay to every original vector. -/
theorem tendsto_zero (hr : 0 < r) (f : Lp ℝ 2 μ) :
    Tendsto (fun t : ℝ ↦ evolution μ p hp hn hmass hsym r C hu t f) atTop (𝓝 0) :=
  DenseDecay.tendsto_zero (evolution μ p hp hn hmass hsym r C hu)
    (fun t _ht u ↦ norm_evolution_le μ p hp hn hmass hsym r C hu t u)
    {u : Lp ℝ 2 μ | Integrable (u : X → ℝ) μ} (L2TestDensity.dense_integrable μ)
    (fun u hu' ↦ tendsto_zero_integrable μ p hp hn hmass hsym r C hu hCK hr u hu') f

end BCCK.HeatL2Decay
