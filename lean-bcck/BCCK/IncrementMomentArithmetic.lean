module
public import BCCK.WeightedBracketMoments

/-! # The exact real-order scalar moment arithmetic for the three source increments -/
@[expose] public section
open MeasureTheory Filter Set
noncomputable section
namespace BCCK.IncrementMomentArithmetic

/-- Jensen for the three nonnegative terms gives the source factor (3^{p-1}). -/
theorem nonneg_three (p a b c : ℝ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a+b+c)^p ≤ (3 : ℝ)^(p-1)*(a^p+b^p+c^p) := by
  have hconv := (convexOn_rpow hp).2
  have hej : ((a+b)/2)^p ≤ (a^p+b^p)/2 := by
    have h := hconv (x := a) (y := b) ha hb
      (a := (1/2 : ℝ)) (b := (1/2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    convert h using 1 <;> ring_nf
  have hconv₂ := hconv (x := (a+b)/2) (y := c) (div_nonneg (add_nonneg ha hb) (by norm_num)) hc
    (a := (2/3 : ℝ)) (b := (1/3 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv₂
  have hmean : ((a+b+c)/3)^p ≤ (a^p+b^p+c^p)/3 := by
    have he : (a+b+c)/3 = (2/3)*((a+b)/2)+(1/3)*c := by ring
    rw [he]
    linarith only [hconv₂,mul_le_mul_of_nonneg_left hej (by norm_num : (0 : ℝ) ≤ 2/3)]
  have hscale := mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) p)
  rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3),
    mul_div_cancel₀ _ ((Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) p).ne')] at hscale
  refine hscale.trans_eq ?_
  calc
    (3 : ℝ)^p * ((a^p+b^p+c^p)/3) =
        ((3 : ℝ)^p/3) * (a^p+b^p+c^p) := by ring
    _ = _ := by
      have he : (3 : ℝ)^p / 3 = (3 : ℝ)^(p-1) := by
        calc
          _ = (3 : ℝ)^p/(3 : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := (Real.rpow_sub (by norm_num : (0 : ℝ) < 3) p 1).symm
      rw [he]

/-- The original signed increment sum is controlled by the three absolute moments. -/
theorem abs_three (p a b c : ℝ) (hp : 1 ≤ p) :
    |a+b+c| ^ p ≤ (3 : ℝ)^(p-1)*(|a| ^ p+|b| ^ p+|c| ^ p) := by
  apply (Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)).trans
    (nonneg_three p |a| |b| |c| hp (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
  exact (abs_add_le (a+b) c).trans (add_le_add (abs_add_le a b) le_rfl)

/-- Raising a squared-order moment estimate recovers the literal original source power. -/
theorem from_squared {p m C D : ℝ} (hp : 0 < p) (hm : 0 ≤ m) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : m^(2/p) ≤ C*D^2) : m ≤ C^(p/2)*D^p := by
  have h₁ := Real.rpow_le_rpow (Real.rpow_nonneg hm _) h (div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 2))
  rw [← Real.rpow_mul hm, Real.mul_rpow hC (sq_nonneg D),
    ← Real.rpow_natCast, ← Real.rpow_mul hD] at h₁
  have h₂ : 2/p*(p/2) = 1 := by field_simp
  rw [h₂,Real.rpow_one] at h₁
  have he : (2:ℝ)*(p/2) = p := by ring
  simpa only [Nat.cast_ofNat, he] using h₁

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- A genuine original almost-sure splitting bounds the true ordinary moment of the increment. -/
theorem sum_le (p : ℝ) (hp : 1 ≤ p) {u a b c : Ω → ℝ}
    (hu : AEMeasurable u P) (he : ∀ᵐ ω ∂P, u ω = a ω+b ω+c ω)
    (ha : Integrable (fun ω ↦ |a ω| ^ p) P) (hb : Integrable (fun ω ↦ |b ω| ^ p) P)
    (hc : Integrable (fun ω ↦ |c ω| ^ p) P) :
    Integrable (fun ω ↦ |u ω| ^ p) P ∧
      (∫ ω, |u ω| ^ p ∂P) ≤ (3 : ℝ)^(p-1) *
        ((∫ ω, |a ω| ^ p ∂P)+(∫ ω, |b ω| ^ p ∂P)+(∫ ω, |c ω| ^ p ∂P)) := by
  have h := ((ha.add hb).add hc).const_mul ((3 : ℝ)^(p-1))
  have hbound : ∀ᵐ ω ∂P, |u ω| ^ p ≤ (3 : ℝ)^(p-1)*(|a ω| ^ p+|b ω| ^ p+|c ω| ^ p) := by
    filter_upwards [he] with ω hω
    rw [hω]
    exact abs_three p _ _ _ hp
  have hi : Integrable (fun ω ↦ |u ω| ^ p) P :=
    h.mono' (((measurable_norm.comp_aemeasurable hu).pow_const p).aestronglyMeasurable)
      (hbound.mono (fun ω hw ↦ by rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hw))
  refine ⟨hi, (integral_mono_ae hi h hbound).trans_eq ?_⟩
  rw [integral_const_mul]
  congr 1
  calc
    _ = (∫ ω, |a ω| ^ p+|b ω| ^ p ∂P) + (∫ ω, |c ω| ^ p ∂P) := by
      simpa only [Pi.add_apply] using integral_add (ha.add hb) hc
    _ = _ := by rw [integral_add ha hb]

end BCCK.IncrementMomentArithmetic
