module
public import BCCK.AdditiveHeatConvolution

/-! # Exact terminal power integral on the original shifted finite time interval -/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace BCCK.ShiftedPowerWindow

/-- The actual terminal power on (s,t] retains the exact interval-length normalization. -/
theorem terminal_power (a s t : ℝ) (ha : -1 < a) (hst : s ≤ t) :
    IntegrableOn (fun τ : ℝ ↦ (t-τ)^a) (Ioc s t) ∧
      (∫ τ in Ioc s t, (t-τ)^a) = (t-s)^(a+1)/(a+1) := by
  have hi : IntervalIntegrable (fun u : ℝ ↦ u^a) volume 0 (t-s) :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hs : IntervalIntegrable (fun u : ℝ ↦ (t-u)^a) volume s t := by
    simpa only [sub_sub_cancel,sub_zero] using (hi.comp_sub_left t).symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hs,?_⟩
  rw [← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u^a) t,
    sub_self,integral_rpow (Or.inl ha),
    Real.zero_rpow (by linarith : a + 1 ≠ 0),sub_zero]

/-- A larger exponent on a bounded positive lag yields the exact horizon factor. -/
theorem lag_power_le (a b u T : ℝ) (hab : b ≤ a) (hu : 0 ≤ u) (huT : u ≤ T)
    (hb : 0 ≤ b) :
    u^a ≤ T^(a-b)*u^b := by
  have hd : 0 ≤ a-b := sub_nonneg.mpr hab
  have he : a = (a-b)+b := by ring
  calc
    u^a = u^(a-b)*u^b := by exact (congrArg (fun x : ℝ ↦ u^x) he).trans (Real.rpow_add_of_nonneg hu hd hb)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu huT hd)
      (Real.rpow_nonneg hu b)

end BCCK.ShiftedPowerWindow

namespace BCCK.ShiftedPowerWindow
variable (T : ℝ)

/-- A shifted terminal power cut off to its actual subinterval. -/
def profile (c a s t : ℝ) (u : ℝ) : ℝ :=
  (Ioc s t).indicator (fun v ↦ c*(t-v)^a) u

/-- Enlarging the real observation window leaves the exact subwindow integral unchanged. -/
theorem profile_integral (c a s t : ℝ) (ha : -1 < a) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) :
    Integrable (profile c a s t) (volume.restrict (Ioc (0 : ℝ) T)) ∧
      (∫ u, profile c a s t u ∂volume.restrict (Ioc (0 : ℝ) T)) =
        c*((t-s)^(a+1)/(a+1)) := by
  have hsub : Ioc s t ⊆ Ioc (0 : ℝ) T :=
    fun _ h ↦ ⟨hs.trans_lt h.1,h.2.trans ht⟩
  have he : (volume.restrict (Ioc (0 : ℝ) T)).restrict (Ioc s t) =
      volume.restrict (Ioc s t) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  have hp := terminal_power a s t ha hst
  constructor
  · unfold profile
    rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,he]
    exact hp.1.const_mul c
  · unfold profile
    rw [integral_indicator measurableSet_Ioc,he,integral_const_mul,hp.2]

/-- An exact local terminal profile is nonnegative for nonnegative coefficients. -/
theorem profile_nonneg (c a s t : ℝ) (hc : 0 ≤ c) (u : ℝ) :
    0 ≤ profile c a s t u := by
  by_cases hu : u ∈ Ioc s t
  · rw [profile,indicator_of_mem hu]
    exact mul_nonneg hc (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
  · rw [profile,indicator_of_notMem hu]

end BCCK.ShiftedPowerWindow
