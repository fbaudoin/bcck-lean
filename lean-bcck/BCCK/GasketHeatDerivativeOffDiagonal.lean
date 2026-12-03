module

public import BCCK.GasketCanonicalHeatDerivatives
public import BCCK.GasketCanonicalUpper
public import BCCK.ForwardDifferenceDerivativeBound
public import BCCK.HeatProfileDilation
public import BCCK.GasketCanonicalLower

/-! # Sub-Gaussian decay and an integrable bound for the first heat time derivative -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatDerivativeOffDiagonal
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric GasketNormalizedMeasure

local notation "μ" => normalized
local notation "r" => (hausdorff/walk)
local notation "q" => (1/(walk-1))
local notation "p" => GasketCanonicalHeat.kernel

/-- Positive-time first derivatives retain sub-Gaussian decay in the original intrinsic distance. -/
theorem subgaussian_derivative :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ t > 0, ∀ x y : Space,
      |deriv (fun s : ℝ ↦ p s x y) t| ≤
        A * t^(-r-1) * Real.exp (-b*((distance x y)^walk/t)^q) := by
  obtain ⟨C,c,hC,hc,hp⟩ := GasketCanonicalUpper.subgaussian_upper
  obtain ⟨M,B,hM,hB,hD⟩ := GasketCanonicalHeatDerivatives.uniform_derivatives
  let b := c*(2:ℝ)^(-q)/2
  have hq : 0 < q := one_div_pos.mpr (by linarith [two_le_walk])
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 < r := div_pos positive_hausdorff positive_walk
  refine ⟨2*C+B,b,by positivity,hb,fun t ht x y ↦ ?_⟩
  let f := fun s : ℝ ↦ p s x y
  let Q := ((distance x y)^walk/t)^q
  let E := Real.exp (-b*Q)
  let h := t*E
  have hQ : 0 ≤ Q :=
    Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ht.le) _
  have hE : 0 < E := Real.exp_pos _
  have hh : 0 < h := mul_pos ht hE
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hb.le hQ])
  have ht2 : t+h ≤ 2*t := by dsimp [h]; nlinarith only [mul_le_mul_of_nonneg_left hE1 ht.le]
  have hspos (s : ℝ) (hs : s ∈ Icc t (t+h)) : 0 < s := ht.trans_le hs.1
  have hcurv (s : ℝ) (hs : s ∈ Icc t (t+h)) : |deriv (deriv f) s| ≤ B*t^(-r-2) :=
    (hD s (hspos s hs) x y).2.2.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ht hs.1 (by linarith)) hB.le)
  have he (s : ℝ) (hs : s ∈ Icc t (t+h)) :
      |f s| ≤ C*t^(-r)*(E*E) := by
    have hs' := hspos s hs
    have hx : 0 ≤ (distance x y)^walk := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have ha : ((distance x y)^walk/(2*t))^q ≤ ((distance x y)^walk/s)^q :=
      Real.rpow_le_rpow (div_nonneg hx (by positivity))
        (div_le_div_of_nonneg_left hx hs' (hs.2.trans ht2)) hq.le
    have heq : ((distance x y)^walk/(2*t))^q = (2:ℝ)^(-q)*Q := by
      rw [show (distance x y)^walk/(2*t) = ((distance x y)^walk/t)/2 by ring,
        Real.div_rpow (div_nonneg hx ht.le) (by norm_num),
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv,mul_comm]
    rw [heq] at ha
    have hexp : Real.exp (-c*((distance x y)^walk/s)^q) ≤ E*E := by
      dsimp only [E]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hc.le)
      dsimp only [b]
      linarith only [h]
    change |p s x y| ≤ _
    rw [abs_of_nonneg (GasketCanonicalHeat.nonnegative_kernel s hs' x y)]
    exact (hp s hs' x y).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht hs.1 (neg_nonpos.mpr hr.le)) hC.le)
      hexp (Real.exp_pos _).le (by positivity))
  have hfwd := ForwardDifferenceDerivativeBound.bound f t h (B*t^(-r-2)) hh
    (fun s hs ↦ (hD s (hspos s hs) x y).1)
    (fun s hs ↦ (hD s (hspos s hs) x y).2.1) hcurv
  have hend := add_le_add (he (t+h) ⟨(lt_add_of_pos_right _ hh).le,le_rfl⟩)
    (he t ⟨le_rfl,(lt_add_of_pos_right _ hh).le⟩)
  calc
    _ ≤ (|f (t+h)|+|f t|)/h + (B*t^(-r-2))*h := hfwd
    _ ≤ (C*t^(-r)*(E*E)+C*t^(-r)*(E*E))/h + (B*t^(-r-2))*h :=
      add_le_add (div_le_div_of_nonneg_right hend hh.le) le_rfl
    _ = _ := by
      change (C*t^(-r)*(E*E)+C*t^(-r)*(E*E))/(t*E) + (B*t^(-r-2))*(t*E) =
        (2*C+B)*t^(-r-1)*E
      rw [show -r-2 = (-r)+(-2) by ring,show -r-1 = (-r)+(-1) by ring,
        Real.rpow_add ht,Real.rpow_add ht,Real.rpow_neg ht.le (2:ℝ),
        Real.rpow_two,Real.rpow_neg_one]
      field_simp [ht.ne',hE.ne']; ring

/-- An original normalized heat row controls every chosen intrinsic exponential profile. -/
theorem profile_comparison (b : ℝ) (hb : 0 < b) :
    ∃ K σ : ℝ, 0 < K ∧ 1 ≤ σ ∧ ∀ t > 0, ∀ x y : Space,
      t^(-r)*Real.exp (-b*((distance x y)^walk/t)^q) ≤ K*p (σ*t) x y := by
  obtain ⟨c,C,hc,hC,hL⟩ := GasketCanonicalLower.subgaussian_lower
  have hq : 0 < q := one_div_pos.mpr (by linarith [two_le_walk])
  obtain ⟨K,hK,σ,hσ,hE⟩ := @HeatProfileDilation.exists_comparison
    Space GasketIntrinsicMetric.metric p r walk q c C hq hc hC
    (by
      intro t ht x y
      change c*t^(-r)*Real.exp (-(C*((distance x y)^walk/t)^q)) ≤ p t x y
      simpa only [neg_mul] using hL t ht x y) b hb
  refine ⟨K,σ,hK,hσ,fun t ht x y ↦ ?_⟩
  have h := hE t ht x y
  have hd : @dist Space GasketIntrinsicMetric.metric.toPseudoMetricSpace.toDist x y =
      distance x y := rfl
  rw [hd] at h
  simpa only [neg_mul] using h

/-- One fixed time dilation gives a pointwise density envelope for the derivative. -/
theorem derivative_kernel_envelope :
    ∃ A σ : ℝ, 0 < A ∧ 1 ≤ σ ∧ ∀ t > 0, ∀ x y : Space,
      |deriv (fun s : ℝ ↦ p s x y) t| ≤ (A/t) * p (σ*t) x y := by
  obtain ⟨J,b,hJ,hb,hD⟩ := subgaussian_derivative
  obtain ⟨K,σ,hK,hσ,hE⟩ := profile_comparison b hb
  refine ⟨J*K,σ,mul_pos hJ hK,hσ,fun t ht x y ↦ ?_⟩
  have he := hE t ht x y
  calc
    _ ≤ J*t^(-r-1)*Real.exp (-b*((distance x y)^walk/t)^q) := hD t ht x y
    _ = (J/t)*(t^(-r)*Real.exp (-b*((distance x y)^walk/t)^q)) := by
      rw [show -r-1 = (-r)+(-1) by ring,Real.rpow_add ht,Real.rpow_neg_one]
      ring
    _ ≤ (J/t)*(K*p (σ*t) x y) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

/-- A fixed positive-time derivative row is measurable, by countable forward differences. -/
theorem measurable_derivative_row (t : ℝ) (ht : 0 < t) (x : Space) :
    Measurable (fun y ↦ deriv (fun s : ℝ ↦ p s x y) t) := by
  let h : ℕ → ℝ := fun n ↦ 1/((n:ℝ)+1)
  have hh : ∀ n, 0 < h n := fun n ↦ by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hh⟩
  have hrow (s : ℝ) : Measurable (p s x) :=
    GasketCanonicalHeat.measurable_kernel.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  apply measurable_of_tendsto_metrizable
    (f := fun n y ↦ (h n)⁻¹ * (p (t+h n) x y-p t x y))
  · exact fun n ↦ measurable_const.mul ((hrow (t+h n)).sub (hrow t))
  · apply tendsto_pi_nhds.2
    intro y
    obtain ⟨A,B,hA,hB,hD⟩ := GasketCanonicalHeatDerivatives.uniform_derivatives
    have hd := (hD t ht x y).1.hasDerivAt
    change Tendsto ((fun a : ℝ ↦ a⁻¹ * (p (t+a) x y-p t x y)) ∘ h)
      atTop (𝓝 (deriv (fun s : ℝ ↦ p s x y) t))
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero_right.comp hlim

/-- The derivative row is integrable, with the exact uniform inverse-time bound. -/
theorem integrable_derivative_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ t > 0, ∀ x : Space,
      Integrable (fun y ↦ deriv (fun s : ℝ ↦ p s x y) t) μ ∧
      (∫ y, |deriv (fun s : ℝ ↦ p s x y) t| ∂μ) ≤ A/t := by
  obtain ⟨A,σ,hA,hσ,hE⟩ := derivative_kernel_envelope
  refine ⟨A,hA,fun t ht x ↦ ?_⟩
  have hs : 0 < σ*t := mul_pos (by linarith) ht
  have hmaj : Integrable (fun y ↦ (A/t)*p (σ*t) x y) μ :=
    (GasketCanonicalHeat.integrable_row (σ*t) hs x).const_mul (A/t)
  have hi := hmaj.mono' (measurable_derivative_row t ht x).aestronglyMeasurable
    (Eventually.of_forall (fun y ↦ by rw [Real.norm_eq_abs]; exact hE t ht x y))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y, (A/t)*p (σ*t) x y ∂μ :=
      integral_mono hi.abs hmaj (hE t ht x)
    _ = A/t := by rw [integral_const_mul,GasketCanonicalHeat.integral_one (σ*t) hs x,mul_one]

end BCCK.GasketHeatDerivativeOffDiagonal
