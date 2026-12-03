module
public import PAM.LogMomentConvexity
public import PAM.ConvexMomentSecants
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Real-order moment convexity and the exact intermittency secant

These are pure inequalities for actual moment limits. No graph dynamics or
Gaussian intermittency theorem is assumed. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace BCCK.MomentRateConvexity
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Actual finite real-order moment limits are convex on the closed source domain p≥1. -/
theorem convex (X : ℝ → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (hn : ∀ t ω, 0 ≤ X t ω)
    (hi : ∀ t > 0, ∀ (p : ℝ), 1 ≤ p → Integrable (fun ω ↦ X t ω^p) P)
    (hp : ∀ t > 0, ∀ (p : ℝ), 1 ≤ p → 0 < ∫ ω, X t ω^p ∂P)
    (rate : ℝ → ℝ)
    (hrate : ∀ (p : ℝ), 1 ≤ p → Tendsto (fun t ↦ Real.log (∫ ω, X t ω^p ∂P)/t) atTop (𝓝 (rate p))) :
    ConvexOn ℝ (Ici 1) rate := by
  refine ⟨convex_Ici 1,?_⟩
  intro p hp' q hq a b ha hb hab
  change rate (a*p+b*q) ≤ a*rate p+b*rate q
  rcases ha.eq_or_lt with rfl | ha
  · have hb1 : b=1 := by linarith
    simp only [zero_mul,zero_add,hb1,one_mul,le_refl]
  rcases hb.eq_or_lt with rfl | hb
  · have ha1 : a=1 := by linarith
    simp only [zero_mul,add_zero,ha1,one_mul,le_refl]
  have hr : 1 ≤ a*p+b*q := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hp' ha.le)
      (mul_le_mul_of_nonneg_left hq hb.le)
    nlinarith
  apply le_of_tendsto_of_tendsto (hrate _ hr)
    (((hrate p hp').const_mul a).add ((hrate q hq).const_mul b))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have h := PAM.LogMomentConvexity.log_moment_interpolation (hX t) (hn t)
    (zero_lt_one.trans_le hp') (zero_lt_one.trans_le hq) ha hb hab
    (hi t ht p hp') (hi t ht q hq) (hp t ht p hp') (hp t ht q hq) (hp t ht _ hr)
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right h ht.le

/-- Convexity with zero first rate and actual positive higher rates gives the exact source chain. -/
theorem strict_normalized (rate : ℝ → ℝ) (hc : ConvexOn ℝ (Ici 1) rate)
    (h1 : rate 1=0) (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hpos : 0 < rate p) :
    (q-1)/(q*(p-1))*rate p ≤ rate q/q ∧ rate p/p < (q-1)/(q*(p-1))*rate p := by
  have hq : 1 < q := hp.trans hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsec := PAM.ConvexMomentSecants.secant_mono rate hc h1 p q hp hpq.le
  have hh := (div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hq)).mp hsec
  constructor
  · apply (le_div_iff₀ hq0).mpr
    have he : (q-1)/(q*(p-1))*rate p*q = rate p*(q-1)/(p-1) := by field_simp
    rw [he]
    exact (div_le_iff₀ (sub_pos.mpr hp)).mpr hh
  · have hd : 0 < q*(p-1) := mul_pos hq0 (sub_pos.mpr hp)
    have he : (q-1)/(q*(p-1))*rate p = ((q-1)*rate p)/(q*(p-1)) := by ring
    rw [he]
    apply (div_lt_div_iff₀ hp0 hd).mpr
    nlinarith [mul_pos hpos (sub_pos.mpr hpq)]

/-- A genuine positive-power lower rate yields divergence at all real orders, not only integers. -/
theorem diverges (rate : ℝ → ℝ) (c β s : ℝ) (hc : 0 < c) (hβ : 0 < β) (hs : 0 < s)
    (hl : ∀ p > 1, c*p*(β^2*(p-1))^s ≤ rate p) :
    Tendsto (fun p ↦ rate p/p) atTop atTop := by
  have hshift : Tendsto (fun p : ℝ ↦ p-1) atTop atTop := tendsto_atTop.mpr (fun b ↦
    (eventually_ge_atTop (b+1)).mono (fun p hp ↦ by linarith))
  have hbase : Tendsto (fun p : ℝ ↦ β^2*(p-1)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (pow_pos hβ 2)).mpr hshift
  have hpow := (tendsto_rpow_atTop hs).comp hbase
  have hcPow : Tendsto (fun p : ℝ ↦ c*(β^2*(p-1))^s) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr hpow
  apply tendsto_atTop_mono' atTop ?_ hcPow
  filter_upwards [eventually_gt_atTop (1:ℝ)] with p hp
  have hh := div_le_div_of_nonneg_right (hl p hp) (zero_lt_one.trans hp).le
  have he : c*p*(β^2*(p-1))^s/p = c*(β^2*(p-1))^s := by field_simp
  rwa [he] at hh
end BCCK.MomentRateConvexity
