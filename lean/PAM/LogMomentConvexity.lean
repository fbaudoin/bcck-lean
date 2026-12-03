module

public import PAM.LpMomentComparison
public import PAM.FiniteMomentExponent
public import PAM.SmallOrderMoments
public import Mathlib.Analysis.Convex.Continuous

/-! # Convexity of finite logarithmic moment rates

Hölder is applied with genuine power integrability. Eventual strict positivity
comes from the rate hypothesis before taking a logarithm. This module has no
graph, Gaussian or spatial-infimum assumptions.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace PAM.LogMomentConvexity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Power integrability supplies the precise finite exponent required by Hölder. -/
theorem memLp_power {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω)
    {r s : ℝ} (hs : 0 < s) (hi : Integrable (fun ω ↦ X ω ^ (r * s)) μ) :
    MemLp (fun ω ↦ X ω ^ r) (ENNReal.ofReal s) μ := by
  apply (integrable_norm_rpow_iff (hX.pow_const r).aestronglyMeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hs)) (by simp)).mp
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn _) r),
    ENNReal.toReal_ofReal hs.le, ← Real.rpow_mul (hn _)] using hi

/-- The weighted Hölder inequality for arbitrary positive real moment orders. -/
theorem moment_interpolation {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω)
    {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hip : Integrable (fun ω ↦ X ω ^ p) μ)
    (hiq : Integrable (fun ω ↦ X ω ^ q) μ) :
    (∫ ω, X ω ^ (a * p + b * q) ∂μ) ≤
      (∫ ω, X ω ^ p ∂μ) ^ a * (∫ ω, X ω ^ q ∂μ) ^ b := by
  have hc : (a⁻¹).HolderConjugate (b⁻¹) := by
    constructor
    · simpa only [inv_inv, inv_one] using hab
    · exact inv_pos.mpr ha
    · exact inv_pos.mpr hb
  have hep : a * p * a⁻¹ = p := by field_simp
  have heq : b * q * b⁻¹ = q := by field_simp
  have hfp := memLp_power hX hn (inv_pos.mpr ha) (hep.symm ▸ hip)
  have hfq := memLp_power hX hn (inv_pos.mpr hb) (heq.symm ▸ hiq)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall (fun ω ↦ Real.rpow_nonneg (hn ω) (a * p)))
    (Filter.Eventually.of_forall (fun ω ↦ Real.rpow_nonneg (hn ω) (b * q))) hfp hfq
  simp_rw [← Real.rpow_mul (hn _), hep, heq] at h
  simp only [one_div, inv_inv] at h
  simpa only [Real.rpow_add_of_nonneg (hn _) (mul_nonneg ha.le hp.le)
    (mul_nonneg hb.le hq.le)] using h

/-- Logarithmic interpolation on the genuine positive moment domain. -/
theorem log_moment_interpolation {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω)
    {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hip : Integrable (fun ω ↦ X ω ^ p) μ)
    (hiq : Integrable (fun ω ↦ X ω ^ q) μ)
    (hposp : 0 < ∫ ω, X ω ^ p ∂μ) (hposq : 0 < ∫ ω, X ω ^ q ∂μ)
    (hposr : 0 < ∫ ω, X ω ^ (a * p + b * q) ∂μ) :
    Real.log (∫ ω, X ω ^ (a * p + b * q) ∂μ) ≤
      a * Real.log (∫ ω, X ω ^ p ∂μ) + b * Real.log (∫ ω, X ω ^ q ∂μ) := by
  have h := Real.log_le_log hposr (moment_interpolation hX hn hp hq ha hb hab hip hiq)
  rw [Real.log_mul (Real.rpow_pos_of_pos hposp _).ne'
    (Real.rpow_pos_of_pos hposq _).ne', Real.log_rpow hposp, Real.log_rpow hposq] at h
  exact h

/-- Passing actual finite moment limits through Hölder proves convexity of
the entire positive-order rate function. -/
theorem convexOn_rates {X : ℝ≥0 → Ω → ℝ} {ℓ : ℝ → ℝ}
    (hX : ∀ t, Measurable (X t)) (hn : ∀ t ω, 0 ≤ X t ω)
    (hint : ∀ t (p : ℝ), 0 < p → Integrable (fun ω ↦ X t ω ^ p) μ)
    (hℓ : ∀ p, 0 < p →
      FiniteMomentExponent.HasExponent (fun t ↦ ∫ ω, X t ω ^ p ∂μ) (ℓ p)) :
    ConvexOn ℝ (Ioi 0) ℓ := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro p hp q hq a b ha hb hab
  change ℓ (a * p + b * q) ≤ a * ℓ p + b * ℓ q
  rcases ha.eq_or_lt with rfl | ha
  · have hb1 : b = 1 := by linarith
    simp only [zero_mul, zero_add, hb1, one_mul, le_refl]
  rcases hb.eq_or_lt with rfl | hb
  · have ha1 : a = 1 := by linarith
    simp only [zero_mul, add_zero, ha1, one_mul, le_refl]
  have hr : 0 < a * p + b * q := add_pos (mul_pos ha hp) (mul_pos hb hq)
  apply le_of_tendsto_of_tendsto (hℓ _ hr).tendsto
    (((hℓ p hp).tendsto.const_mul a).add ((hℓ q hq).tendsto.const_mul b))
  filter_upwards [(hℓ p hp).positive, (hℓ q hq).positive, (hℓ _ hr).positive]
    with t htp htq htr
  have h := div_le_div_of_nonneg_right
    (log_moment_interpolation (hX t) (hn t) hp hq ha hb hab
      (hint t p hp) (hint t q hq) htp htq htr) t.coe_nonneg
  simpa only [add_div, mul_div_assoc] using h

/-- Finite convex rates are continuous at every positive real order. -/
theorem continuousOn_rates {X : ℝ≥0 → Ω → ℝ} {ℓ : ℝ → ℝ}
    (hX : ∀ t, Measurable (X t)) (hn : ∀ t ω, 0 ≤ X t ω)
    (hint : ∀ t (p : ℝ), 0 < p → Integrable (fun ω ↦ X t ω ^ p) μ)
    (hℓ : ∀ p, 0 < p →
      FiniteMomentExponent.HasExponent (fun t ↦ ∫ ω, X t ω ^ p ∂μ) (ℓ p)) :
    ContinuousOn ℓ (Ioi 0) :=
  (convexOn_rates hX hn hint hℓ).continuousOn isOpen_Ioi

/-- Moment monotonicity is valid also when the smaller order is below one. -/
theorem moment_le_moment_rpow [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hn : ∀ ω, 0 ≤ X ω) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hiq : Integrable (fun ω ↦ X ω ^ q) μ) :
    (∫ ω, X ω ^ p ∂μ) ≤ (∫ ω, X ω ^ q ∂μ) ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have h := SmallOrderMoments.moment_le_mean_rpow hiq
    (fun ω ↦ Real.rpow_nonneg (hn ω) q) (div_pos hp hq) ((div_le_one hq).mpr hpq)
  have he : q * (p / q) = p := by field_simp
  simpa only [← Real.rpow_mul (hn _), he] using h

/-- The ratio of the finite moment rate to its order is nondecreasing. -/
theorem monotoneOn_rate_div [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} {ℓ : ℝ → ℝ} (hn : ∀ t ω, 0 ≤ X t ω)
    (hint : ∀ t (p : ℝ), 0 < p → Integrable (fun ω ↦ X t ω ^ p) μ)
    (hℓ : ∀ p, 0 < p →
      FiniteMomentExponent.HasExponent (fun t ↦ ∫ ω, X t ω ^ p ∂μ) (ℓ p)) :
    MonotoneOn (fun p ↦ ℓ p / p) (Ioi 0) := by
  intro p hp q hq hpq
  have hrate : ℓ p ≤ (p / q) * ℓ q := by
    apply le_of_tendsto_of_tendsto (hℓ p hp).tendsto ((hℓ q hq).tendsto.const_mul (p / q))
    filter_upwards [(hℓ p hp).positive, (hℓ q hq).positive] with t htp htq
    have h := Real.log_le_log htp
      (moment_le_moment_rpow (hn t) hp hpq (hint t q hq))
    rw [Real.log_rpow htq] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h t.coe_nonneg
  apply (div_le_iff₀ hp).mpr
  calc
    ℓ p ≤ (p / q) * ℓ q := hrate
    _ = (ℓ q / q) * p := by ring

end PAM.LogMomentConvexity
