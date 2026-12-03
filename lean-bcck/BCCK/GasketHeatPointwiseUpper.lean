module
public import BCCK.GasketHeatKernelOscillation
public import Mathlib.MeasureTheory.Integral.Prod

/-! # From normalized two-ball averages to pointwise gasket heat-kernel bounds -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatPointwiseUpper
open GasketDilationSpace GasketNormalizedMeasure GasketIntrinsicMetric
open GasketHeatKernel GasketHeatEvaluation GasketHeatKernelOscillation
open GasketLocalResistance GasketDimensions

local notation "μ" => normalized
local notation "B" => GasketBallVolume.ball
local notation "d" => distance
local notation "β" => (resistanceExponent/2)

variable (S : Semigroup)

/-- The factor in the sub-Gaussian exponent for the original intrinsic metric. -/
def travelExponent (t : ℝ) (x y : Space) : ℝ :=
  ((d x y)^walk/t)^(1/(walk-1))

/-- The literal two-ball kernel integral normalized by the two ball-indicator norms. -/
def normalizedAverage (t : ℝ) (x y : Space) (r : ℝ) : ℝ :=
  (∫ a in B x r, ∫ b in B y r, kernel S t a b ∂μ ∂μ) /
    Real.sqrt ((μ).real (B x r)*(μ).real (B y r))

theorem normalizedAverage_lower (t : ℝ) (ht : 0 < t) (x y : Space) (r : ℝ) (hr : 0 < r)
    (L : ℝ) (hL : ∀ a ∈ B x r, ∀ b ∈ B y r, L ≤ kernel S t a b) :
    L*Real.sqrt ((μ).real (B x r)*(μ).real (B y r)) ≤ normalizedAverage S t x y r := by
  let X := B x r
  let Y := B y r
  have hX := ball_measurable x r
  have hY := ball_measurable y r
  have hXf := ball_finite x r hr
  have hYf := ball_finite y r hr
  have hx : 0 < (μ).real X := ENNReal.toReal_pos (ball_pos x r hr) hXf
  have hy : 0 < (μ).real Y := ENNReal.toReal_pos (ball_pos y r hr) hYf
  obtain ⟨M,_,hM⟩ := uniform_abs_bound S
  let K := M*t^(-hausdorff/walk)
  have hk (a b : Space) : ‖kernel S t a b‖ ≤ K := by
    rw [Real.norm_eq_abs]
    exact hM t ht a b
  have hC := continuous_slice S t ht
  have hI (a : Space) : IntegrableOn (kernel S t a) Y μ := by
    refine (μ).integrableOn_of_bounded (M := K) hYf
      ((hC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    exact ae_of_all _ (hk a)
  have hJ : IntegrableOn (fun a ↦ ∫ b in Y, kernel S t a b ∂μ) X μ := by
    have : IsFiniteMeasure ((μ).restrict Y) := ⟨by rw [Measure.restrict_apply_univ]; exact hYf.lt_top⟩
    refine (μ).integrableOn_of_bounded (M := K * (μ).real Y) hXf
      (hC.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    exact ae_of_all _ (fun a ↦ norm_setIntegral_le_of_norm_le_const_ae hYf.lt_top (ae_of_all _ (hk a)))
  have hyLower (a : Space) (ha : a ∈ X) : (μ).real Y*L ≤ ∫ b in Y, kernel S t a b ∂μ := by
    have h := setIntegral_mono_on (integrableOn_const (C := L) hYf) (hI a) hY (hL a ha)
    rwa [setIntegral_const,smul_eq_mul] at h
  have h := setIntegral_mono_on (integrableOn_const (C := (μ).real Y*L) hXf) hJ hX hyLower
  rw [setIntegral_const,smul_eq_mul] at h
  unfold normalizedAverage
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hx hy))).mpr
  rw [mul_assoc,Real.mul_self_sqrt (mul_nonneg hx.le hy.le)]
  convert h using 1
  ring

private theorem sqrt_ball_product_lower (c : ℝ) (hc : 0 < c)
    (hV : ∀ (x : Space) (r : ℝ), 0 < r → ENNReal.ofReal (c*r^hausdorff) ≤ μ (B x r))
    (x y : Space) (r : ℝ) (hr : 0 < r) :
    c*r^hausdorff ≤ Real.sqrt ((μ).real (B x r)*(μ).real (B y r)) := by
  have hz (z : Space) : c*r^hausdorff ≤ (μ).real (B z r) := by
    have h := ENNReal.toReal_mono (ball_finite z r hr) (hV z r hr)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hr.le _))] at h
  have hcr : 0 ≤ c*r^hausdorff := mul_nonneg hc.le (Real.rpow_nonneg hr.le _)
  apply (Real.le_sqrt hcr (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mpr
  rw [sq]
  exact mul_le_mul (hz x) (hz y) hcr ENNReal.toReal_nonneg

private theorem near_travel_le {t : ℝ} (ht : 0 < t) {x y : Space}
    (h : d x y ≤ 4*t^(1/walk)) :
    travelExponent t x y ≤ ((4:ℝ)^walk)^(1/(walk-1)) := by
  have hd : 0 ≤ d x y := ENNReal.toReal_nonneg
  have hwalk : 0 < walk-1 := sub_pos.mpr ((by norm_num : (1:ℝ) < 2).trans_le two_le_walk)
  unfold travelExponent
  apply Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hd _) ht.le) _
    (div_nonneg zero_le_one hwalk.le)
  apply (div_le_iff₀ ht).mpr
  have hb := Real.rpow_le_rpow hd h positive_walk.le
  rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Real.rpow_nonneg ht.le _),← Real.rpow_mul ht.le,
    one_div_mul_cancel positive_walk.ne',Real.rpow_one] at hb

private theorem far_radius_factors (t c Q : ℝ) (ht : 0 < t) :
    let R := t^(1/walk)
    let κ := c/(2*hausdorff)
    let r := R*Real.exp (-κ*Q)
    r^hausdorff = t^(hausdorff/walk)*Real.exp (-(c/2)*Q) ∧
      (r/R)^β = Real.exp (-(κ*β)*Q) := by
  dsimp only
  have hR := Real.rpow_pos_of_pos ht (1/walk)
  constructor
  · rw [Real.mul_rpow hR.le (Real.exp_pos _).le,← Real.rpow_mul ht.le,← Real.exp_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      field_simp [positive_hausdorff.ne']
  · rw [mul_comm, mul_div_cancel_right₀ _ hR.ne', ← Real.exp_mul]
    congr 1
    ring

/-- Spatial regularity converts an averaged sub-Gaussian estimate to the exact pointwise bound. -/
theorem subgaussian_upper_of_averaged
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (havg : ∀ t > 0, ∀ x y : Space, ∀ r > 0, r ≤ d x y/4 →
      normalizedAverage S t x y r ≤ A*Real.exp (-c*travelExponent t x y)) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ t > 0, ∀ x y : Space,
      kernel S t x y ≤ C*t^(-hausdorff/walk)*Real.exp (-a*travelExponent t x y) := by
  obtain ⟨U,hU,hUpper⟩ := uniform_upper_bound S
  obtain ⟨K,hK,hOsc⟩ := uniform_oscillation S
  obtain ⟨V,W,hV,_,hMass⟩ := GasketBallVolume.ahlfors
  let κ := c/(2*hausdorff)
  have hκ : 0 < κ := by dsimp [κ]; positivity [positive_hausdorff]
  have hβ : 0 < β := half_pos resistanceExponent_pos
  let a := min (c/2) (κ*β)
  have ha : 0 < a := lt_min (half_pos hc) (mul_pos hκ hβ)
  let q₀ := ((4:ℝ)^walk)^(1/(walk-1))
  let C := max (U*Real.exp (a*q₀)) (2*K+A/V)
  have hC : 0 < C := (mul_pos hU (Real.exp_pos _)).trans_le (le_max_left _ _)
  refine ⟨C,a,hC,ha,fun t ht x y ↦ ?_⟩
  let R := t^(1/walk)
  let Q := travelExponent t x y
  let F := t^(-hausdorff/walk)
  have hR : 0 < R := Real.rpow_pos_of_pos ht _
  have hQ : 0 ≤ Q := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ht.le) _
  have hF : 0 < F := Real.rpow_pos_of_pos ht _
  change kernel S t x y ≤ C*F*Real.exp (-a*Q)
  by_cases hnear : d x y ≤ 4*R
  · have hq : Q ≤ q₀ := near_travel_le ht hnear
    have hp : 1 ≤ Real.exp (a*q₀)*Real.exp (-a*Q) := by
      rw [← Real.exp_add,← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hq ha.le])
    calc
      _ ≤ U*F := hUpper t ht x y
      _ ≤ U*F*(Real.exp (a*q₀)*Real.exp (-a*Q)) := le_mul_of_one_le_right (by positivity) hp
      _ = (U*Real.exp (a*q₀))*F*Real.exp (-a*Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hF.le)
        (Real.exp_pos _).le
  · let r := R*Real.exp (-κ*Q)
    have hr : 0 < r := mul_pos hR (Real.exp_pos _)
    have hrR : r ≤ R := mul_le_of_le_one_right hR.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hQ))
    have hnear' : R ≤ d x y/4 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      linarith [lt_of_not_ge hnear]
    obtain ⟨hrV,hrO⟩ := far_radius_factors t c Q ht
    let err := 2*K*F*(r/R)^β
    have hk (u : Space) (hu : u ∈ B x r) (v : Space) (hv : v ∈ B y r) :
        kernel S t x y-err ≤ kernel S t u v := by
      have hux : d x u ≤ r := by rw [distance_comm x u]; exact (show d u x < r from hu).le
      have hvy : d y v ≤ r := by rw [distance_comm y v]; exact (show d v y < r from hv).le
      have hpow (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ r) : (q/R)^β ≤ (r/R)^β :=
        Real.rpow_le_rpow (div_nonneg hq hR.le) (div_le_div_of_nonneg_right hq' hR.le) hβ.le
      have h := le_abs_self (kernel S t x y-kernel S t u v) |>.trans (hOsc t ht x y u v)
      have hh := add_le_add (hpow (d x u) ENNReal.toReal_nonneg hux)
        (hpow (d y v) ENNReal.toReal_nonneg hvy)
      have hep := mul_le_mul_of_nonneg_left hh (mul_nonneg hK.le hF.le)
      change kernel S t x y-(2*K*F*(r/R)^β) ≤ _
      change kernel S t x y-kernel S t u v ≤ K*F*
        ((d x u/R)^β+(d y v/R)^β) at h
      linarith only [h,hep]
    let M := Real.sqrt ((μ).real (B x r)*(μ).real (B y r))
    have hlow : (kernel S t x y-err)*M ≤ A*Real.exp (-c*Q) :=
      (normalizedAverage_lower S t ht x y r hr _ hk).trans (havg t ht x y r hr (hrR.trans hnear'))
    have hvol : V*r^hausdorff ≤ M :=
      sqrt_ball_product_lower V hV (fun z s hs ↦ (hMass z s hs).1) x y r hr
    have hVm : 0 < V*r^hausdorff := mul_pos hV (Real.rpow_pos_of_pos hr _)
    have hratio : A*Real.exp (-c*Q)/M ≤ A*Real.exp (-c*Q)/(V*r^hausdorff) :=
      div_le_div_of_nonneg_left (mul_nonneg hA.le (Real.exp_pos _).le) hVm hvol
    have hp : kernel S t x y ≤ err + A*Real.exp (-c*Q)/(V*r^hausdorff) := by
      have h := ((le_div_iff₀ (hVm.trans_le hvol)).mpr hlow).trans hratio
      linarith
    have he : A*Real.exp (-c*Q)/(V*r^hausdorff) = (A/V)*F*Real.exp (-(c/2)*Q) := by
      change r^hausdorff = t^(hausdorff/walk)*Real.exp (-(c/2)*Q) at hrV
      rw [hrV]
      have hsplit : Real.exp (-c*Q) = Real.exp (-(c/2)*Q)*Real.exp (-(c/2)*Q) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsplit]
      have hFn : F = (t^(hausdorff/walk))⁻¹ := by
        unfold F
        rw [neg_div,Real.rpow_neg ht.le]
      rw [hFn]
      field_simp [(Real.exp_pos (-(c/2)*Q)).ne', hV.ne',
        (Real.rpow_pos_of_pos ht (hausdorff/walk)).ne']
    have hErr : err = 2*K*F*Real.exp (-(κ*β)*Q) := by
      change (r/R)^β = Real.exp (-(κ*β)*Q) at hrO
      change 2*K*F*(r/R)^β = _; rw [hrO]
    have hExp (k : ℝ) (hk : a ≤ k) : Real.exp (-k*Q) ≤ Real.exp (-a*Q) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hk hQ])
    rw [hErr,he] at hp
    calc
      _ ≤ _ := hp
      _ ≤ (2*K*F)*Real.exp (-a*Q)+(A/V*F)*Real.exp (-a*Q) :=
        add_le_add (mul_le_mul_of_nonneg_left (hExp (κ*β) (min_le_right _ _)) (by positivity))
          (mul_le_mul_of_nonneg_left (hExp (c/2) (min_le_left _ _)) (by positivity))
      _ = (2*K+A/V)*F*Real.exp (-a*Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hF.le)
        (Real.exp_pos _).le

end BCCK.GasketHeatPointwiseUpper
