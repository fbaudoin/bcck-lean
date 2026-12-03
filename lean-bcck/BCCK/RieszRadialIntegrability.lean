module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # The exact two radial integrability thresholds for a Riesz spectral weight -/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace BCCK.RieszRadialIntegrability

/-- Radial integrand after the Euclidean measure and Riesz spectrum have been combined. -/
def profile (b q r : ℝ) : ℝ := r ^ (b-1) / (1+r^2)^q

private theorem profile_measurable (b q : ℝ) : Measurable (profile b q) :=
  (measurable_id.pow_const _).div
    ((measurable_const.add (measurable_id.pow_const (2:ℕ))).pow_const _)

private theorem profile_nonneg (b q r : ℝ) (hr : 0 < r) : 0 ≤ profile b q r := by
  unfold profile
  positivity

private theorem tail_bound (b q r : ℝ) (hq : 0 ≤ q) (hr : 1 ≤ r) :
    r ^ (b-1-2*q) ≤ (2:ℝ)^q * profile b q r ∧ profile b q r ≤ r^(b-1-2*q) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have h₀ : 0 < r^2 := sq_pos_of_pos hr₀
  have h₁ : 1 ≤ r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ r+1 by positivity)]
  have hlow := Real.rpow_le_rpow h₀.le (show r^2 ≤ 1+r^2 by linarith) hq
  have hhigh := Real.rpow_le_rpow (show 0 ≤ 1+r^2 by positivity) (show 1+r^2 ≤ 2*r^2 by linarith) hq
  have he : (r^2)^q = r^(2*q) := by
    rw [← Real.rpow_two,← Real.rpow_mul hr₀.le]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₀.le,he] at hhigh
  rw [he] at hlow
  have hpos : 0 < (1+r^2)^q := Real.rpow_pos_of_pos (by positivity) _
  have hp : 0 < r^(2*q) := Real.rpow_pos_of_pos hr₀ _
  rw [Real.rpow_sub hr₀]
  unfold profile
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hp hpos).mpr
    calc
      _ ≤ r^(b-1) * ((2:ℝ)^q * r^(2*q)) :=
        mul_le_mul_of_nonneg_left hhigh (Real.rpow_nonneg hr₀.le _)
      _ = _ := by ring
  · exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr₀.le _) hp hlow

/-- A strictly positive Riesz deficit handles the origin. The infinite tail is integrable
exactly when the denominator exponent exceeds half that deficit. -/
theorem integrableOn_iff (b q : ℝ) (hb : 0 < b) (hq : 0 ≤ q) :
    IntegrableOn (profile b q) (Ioi (0:ℝ)) ↔ b < 2*q := by
  have hnear : IntegrableOn (profile b q) (Ioc (0:ℝ) 1) := by
    have hI : IntegrableOn (fun r : ℝ ↦ r^(b-1)) (Ioc (0:ℝ) 1) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    apply hI.mono' (profile_measurable b q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (profile_nonneg b q r hr.1)]
    unfold profile
    have hden : 1 ≤ (1+r^2)^q := Real.one_le_rpow (by linarith [sq_nonneg r]) hq
    exact div_le_self (Real.rpow_nonneg hr.1.le _) hden
  have htail :
      IntegrableOn (profile b q) (Ioi (1:ℝ)) ↔
        IntegrableOn (fun r : ℝ ↦ r^(b-1-2*q)) (Ioi (1:ℝ)) := by
    constructor
    · intro h
      apply (h.const_mul ((2:ℝ)^q)).mono' (measurable_id.pow_const _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hp : 0 < r := zero_lt_one.trans hr
      change ‖r^(b-1-2*q)‖ ≤ _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact (tail_bound b q r hq hr.le).1
    · intro h
      apply h.mono' (profile_measurable b q).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (profile_nonneg b q r (zero_lt_one.trans hr))]
      exact (tail_bound b q r hq hr.le).2
  have hsplit : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact zero_lt_one.trans h
    · intro hx
      exact (le_or_gt x 1).elim (fun h ↦ Or.inl ⟨hx,h⟩) Or.inr
  constructor
  · intro h
    have h' := (htail.mp (h.mono_set (Ioi_subset_Ioi (by norm_num))))
    have h₁ := (integrableOn_Ioi_rpow_iff zero_lt_one).mp h'
    linarith
  · intro h
    rw [← hsplit]
    exact hnear.union (htail.mpr ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)))

end BCCK.RieszRadialIntegrability
