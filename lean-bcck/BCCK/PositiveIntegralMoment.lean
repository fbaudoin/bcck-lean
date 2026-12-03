module
public import BCCK.NonnegativeKernelOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Moments of original nonnegative spatial averages

The estimate integrates a deterministic majorant for the sectional moment root.
Weighted Hölder and Tonelli keep infinite spatial profiles in the conclusion.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.PositiveIntegralMoment

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure Ω) [SFinite P]

omit [SFinite μ] in
private theorem weighted_holder {q : ℝ} (hq : 1 < q)
    (u w : X → ℝ≥0∞) (hu : Measurable u) (hw : Measurable w) :
    (∫⁻ y, u y * w y ∂μ) ^ q ≤
      (∫⁻ y, u y ^ q * w y ∂μ) * (∫⁻ y, w y ∂μ) ^ (q-1) := by
  let k := q.conjExponent
  have hc : q.HolderConjugate k := Real.HolderConjugate.conjExponent hq
  have hp := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc
    (f := fun y ↦ u y * w y ^ (1/q)) (g := fun y ↦ w y ^ (1/k))
    (hu.mul (hw.pow_const _)).aemeasurable (hw.pow_const _).aemeasurable
  have hU (y : X) : ((fun y ↦ u y * w y ^ (1/q)) * (fun y ↦ w y ^ (1/k))) y = u y * w y := by
    change (u y * w y ^ (1/q)) * w y ^ (1/k) = _
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by have := hc.symm.pos; positivity)]
    rw [hc.one_div_add_one_div, div_self one_ne_zero, ENNReal.rpow_one]
  have hpow {e : ℝ} (he : e ≠ 0) (b : ℝ≥0∞) : (b ^ (1/e)) ^ e = b := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel he, ENNReal.rpow_one]
  have hA (y : X) : (u y * w y ^ (1/q)) ^ q = u y ^ q * w y := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg,hpow hc.pos.ne']
  simp only [hU,hA,hpow hc.symm.pos.ne'] at hp
  have hp' := ENNReal.rpow_le_rpow hp hc.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hc.nonneg,hpow hc.pos.ne',← ENNReal.rpow_mul] at hp'
  have hk : (1/k)*q = q-1 := by
    have h := congrArg (fun a : ℝ ↦ a*q) hc.one_div_add_one_div
    rw [add_mul,one_div_mul_cancel hc.pos.ne',div_self one_ne_zero,one_mul] at h
    linarith
  rwa [hk] at hp'

omit [SFinite μ] in
/-- Extended Jensen for real orders at least one under the actual probability measure. -/
theorem probability_jensen [IsProbabilityMeasure μ] (q : ℝ) (hq : 1 ≤ q)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) ^ q ≤ ∫⁻ x, f x ^ q ∂μ := by
  rcases hq.eq_or_lt with rfl | hq
  · simp only [ENNReal.rpow_one,le_refl]
  · simpa only [mul_one,lintegral_const,measure_univ,ENNReal.one_rpow] using
      weighted_holder μ hq f (fun _ ↦ 1) hf measurable_const

/-- A deterministic bound on each sectional moment controls the full spatial integral. -/
theorem pow_average (q : ℝ) (hq : 1 ≤ q)
    (u : X × Ω → ℝ≥0∞) (hu : Measurable u)
    (w : X → ℝ≥0∞) (hw : Measurable w)
    (h : ∀ y, (∫⁻ ω, u (y,ω) ^ q ∂P) ≤ 1) :
    (∫⁻ ω, (∫⁻ y, u (y,ω) * w y ∂μ) ^ q ∂P) ≤ (∫⁻ y, w y ∂μ) ^ q := by
  let F (y : X) (ω : Ω) := u (y,ω) ^ q * w y
  have hF : Measurable (Function.uncurry (fun ω y ↦ F y ω)) := by
    exact ((hu.comp (measurable_snd.prodMk measurable_fst)).pow_const q).mul
      (hw.comp measurable_snd)
  have hs : (∫⁻ ω, ∫⁻ y, F y ω ∂μ ∂P) ≤ ∫⁻ y, w y ∂μ := by
    rw [lintegral_lintegral_swap hF.aemeasurable]
    apply lintegral_mono
    intro y
    have hm : Measurable (fun ω : Ω ↦ u (y,ω) ^ q) :=
      (hu.comp (measurable_const.prodMk measurable_id)).pow_const q
    change (∫⁻ ω, u (y,ω) ^ q * w y ∂P) ≤ w y
    rw [lintegral_mul_const _ hm]
    simpa only [one_mul] using mul_le_mul' (h y) (le_refl (w y))
  rcases hq.eq_or_lt with rfl | hq'
  · simpa only [F,ENNReal.rpow_one] using hs
  · calc
      _ ≤ ∫⁻ ω, (∫⁻ y, F y ω ∂μ) * (∫⁻ y, w y ∂μ) ^ (q-1) ∂P := by
        apply lintegral_mono
        intro ω
        exact weighted_holder μ hq' (fun y ↦ u (y,ω)) w
          (hu.comp (measurable_id.prodMk measurable_const)) hw
      _ = (∫⁻ ω, ∫⁻ y, F y ω ∂μ ∂P) * (∫⁻ y, w y ∂μ) ^ (q-1) := by
        have hmeas : Measurable (fun ω ↦ ∫⁻ y, F y ω ∂μ) := hF.lintegral_prod_right'
        exact lintegral_mul_const _ hmeas
      _ ≤ (∫⁻ y, w y ∂μ) * (∫⁻ y, w y ∂μ) ^ (q-1) := mul_le_mul' hs le_rfl
      _ = (∫⁻ y, w y ∂μ) ^ q := by
        conv_lhs => lhs; rw [← ENNReal.rpow_one (∫⁻ y, w y ∂μ)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hq),
          show 1+(q-1) = q by ring]

/-- Exact nonnegative profile smoothing under a positive finite heat majorant. -/
theorem kernel_moment (q : ℝ) (hq : 1 ≤ q)
    (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K) (x : X)
    (H f : X → ℝ≥0∞) (hH : Measurable H) (hf : Measurable f)
    (hH₀ : ∀ y, H y ≠ 0) (hHtop : ∀ y, H y ≠ ⊤)
    (h : ∀ y, (∫⁻ ω, K ((x,y),ω) ^ q ∂P) ≤ H y ^ q) :
    (∫⁻ ω, NonnegativeKernelOperator.apply μ K f (x,ω) ^ q ∂P) ≤
      (∫⁻ y, H y * f y ∂μ) ^ q := by
  let u (b : X × Ω) := K ((x,b.1),b.2) / H b.1
  have hu : Measurable u := (hK.comp (by fun_prop)).div (hH.comp measurable_fst)
  have hb (y : X) : (∫⁻ ω, u (y,ω) ^ q ∂P) ≤ 1 := by
    have hh : Measurable (fun ω ↦ K ((x,y),ω) ^ q) :=
      (hK.comp (measurable_const.prodMk measurable_id)).pow_const _
    have hnonneg : 0 ≤ q := zero_le_one.trans hq
    have h0 : H y ^ q ≠ 0 := by
      exact (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hH₀ y)) (hHtop y) : 0 < H y ^ q).ne'
    have ht : H y ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hnonneg (hHtop y)
    change (∫⁻ ω, (K ((x,y),ω) / H y) ^ q ∂P) ≤ 1
    simp_rw [ENNReal.div_rpow_of_nonneg _ _ hnonneg,div_eq_mul_inv]
    rw [lintegral_mul_const _ hh]
    exact (mul_le_mul' (h y) le_rfl).trans_eq (ENNReal.mul_inv_cancel h0 ht)
  have hh := pow_average μ P q hq u hu (fun y ↦ H y * f y) (hH.mul hf) hb
  have he (ω : Ω) : (∫⁻ y, u (y,ω) * (H y * f y) ∂μ) =
      NonnegativeKernelOperator.apply μ K f (x,ω) := by
    apply lintegral_congr
    intro y
    simp only [u,div_eq_mul_inv, ← mul_assoc]
    rw [mul_assoc (K _), ENNReal.inv_mul_cancel (hH₀ y) (hHtop y), mul_one]
  simpa only [he] using hh

omit [SFinite P] in
/-- The ordinary real Lq bound gives the exact extended nonnegative moment bound. -/
theorem ofReal_moment_le (q : ℝ) (hq : 0 < q) (g : Ω → ℝ)
    (hg : MemLp g (ENNReal.ofReal q) P) (h₀ : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (A : ℝ) (hA : lpNorm g (ENNReal.ofReal q) P ≤ A) :
    (∫⁻ ω, ENNReal.ofReal (g ω) ^ q ∂P) ≤ (ENNReal.ofReal A) ^ q := by
  have hr : eLpNorm g (ENNReal.ofReal q) P =
      (∫⁻ ω, ENNReal.ofReal (g ω) ^ q ∂P) ^ (1/q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable,ENNReal.toReal_ofReal hq.le]
    apply congrArg (fun a : ℝ≥0∞ ↦ a ^ (1/q))
    apply lintegral_congr_ae
    filter_upwards [h₀] with ω hw
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hw]
  have he : eLpNorm g (ENNReal.ofReal q) P ≤ ENNReal.ofReal A := by
    rw [← ofReal_lpNorm hg]
    exact ENNReal.ofReal_le_ofReal hA
  rw [hr] at he
  exact (ENNReal.rpow_inv_le_iff hq).mp (by simpa only [one_div] using he)
end BCCK.PositiveIntegralMoment
