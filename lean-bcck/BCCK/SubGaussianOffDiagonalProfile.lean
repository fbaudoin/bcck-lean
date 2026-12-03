module

public import BCCK.DyadicExponentialTail

/-! # Actual uniform offdiagonal scalar sub-Gaussian profiles

Polynomial absorption is applied after exact time/distance normalization.
Constants are chosen before every positive scale and time. These are scalar
facts, not supplied exit-density or killed-kernel bounds.
-/

@[expose] public section
open Filter
open scoped Topology
noncomputable section
namespace BCCK.SubGaussianOffDiagonalProfile

/-- The actual scalar upper profile with positive geometric scale a and time s. -/
def profile (r q b a s : ℝ) : ℝ := s ^ (-r) * Real.exp (-(b * (a / s) ^ q))

/-- Exact normalization retains both the scale factor and the full polynomial exponent. -/
theorem normalize (r q b a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hq : q ≠ 0) :
    profile r q b a s = a ^ (-r) * (((a / s) ^ q) ^ (r / q) *
      Real.exp (-(b * (a / s) ^ q))) := by
  have hqr : q * (r / q) = r := by field_simp
  rw [← Real.rpow_mul (div_nonneg ha.le hs.le), hqr,
    Real.div_rpow ha.le hs.le]
  have hsc : a ^ (-r) * (a ^ r / s ^ r) = s ^ (-r) := by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hs.le]
    field_simp [(Real.rpow_pos_of_pos ha r).ne', (Real.rpow_pos_of_pos hs r).ne']
  change s ^ (-r) * _ = a ^ (-r) * ((a ^ r / s ^ r) * _)
  rw [← mul_assoc, hsc]

/-- A genuine polynomial/exponential bound includes all positive arguments, including below1. -/
theorem polynomial_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ u > 0, u ^ a * Real.exp (-b * u) ≤ K := by
  obtain ⟨K, hK, habs⟩ := DyadicExponentialTail.polynomial_absorption a b hb
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hu
  by_cases hsmall : u ≤ 1
  · have hp := Real.rpow_le_one hu.le hsmall ha
    have he : Real.exp (-b * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hu.le)
    calc
      _ ≤ 1 * 1 := mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
      _ ≤ max 1 K := by simpa only [one_mul] using le_max_left 1 K
  · calc
      _ ≤ K * Real.exp (-(b / 2) * u) := habs u (le_of_not_ge hsmall)
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (half_pos hb).le) hu.le)) hK.le
      _ ≤ max 1 K := by simpa only [mul_one] using le_max_right 1 K

/-- One structural constant bounds the profile at EVERY positive time and geometric scale. -/
theorem uniform_bound (r q b : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ a > 0, ∀ s > 0, profile r q b a s ≤ K * a ^ (-r) := by
  obtain ⟨K, hK, hbound⟩ := polynomial_bound (r / q) b (div_nonneg hr hq.le) hb
  refine ⟨K, hK, ?_⟩
  intro a ha s hs
  rw [normalize r q b a s ha hs hq.ne']
  simpa only [neg_mul] using
    (mul_le_mul_of_nonneg_left (hbound _ (Real.rpow_pos_of_pos (div_pos ha hs) q))
      (Real.rpow_nonneg ha.le (-r))).trans_eq (mul_comm _ _)

/-- Small positive times retain the full exponentially small normalized distance factor. -/
theorem small_time_bound (r q b : ℝ) (hq : 0 < q) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ a > 0, ∀ s > 0, s ≤ a →
      profile r q b a s ≤ K * a ^ (-r) * Real.exp (-(b / 2) * (a / s) ^ q) := by
  obtain ⟨K, hK, hbound⟩ := DyadicExponentialTail.polynomial_absorption (r / q) b hb
  refine ⟨K, hK, ?_⟩
  intro a ha s hs hsa
  have hu : 1 ≤ (a / s) ^ q := Real.one_le_rpow ((one_le_div hs).mpr hsa) hq.le
  rw [normalize r q b a s ha hs hq.ne']
  have h := mul_le_mul_of_nonneg_left (hbound _ hu) (Real.rpow_nonneg ha.le (-r))
  simpa only [neg_mul, ← mul_assoc, mul_comm (a ^ (-r)) K] using h

/-- The actual offdiagonal profile tends to zero at positive time zero, for every real r. -/
theorem tendsto_zero (r q b a : ℝ) (ha : 0 < a) (hq : 0 < q) (hb : 0 < b) :
    Tendsto (profile r q b a) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq)).const_mul_atTop
    (Real.rpow_pos_of_pos ha q)
  have hu : Tendsto (fun s : ℝ ↦ (a / s) ^ q) (𝓝[>] 0) atTop := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.div_rpow ha.le hs.le, Real.rpow_neg hs.le]
    ring
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r / q) b hb).comp hu).const_mul
    (a ^ (-r))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simpa only [Function.comp_def, neg_mul] using (normalize r q b a s ha hs hq.ne').symm

end BCCK.SubGaussianOffDiagonalProfile
