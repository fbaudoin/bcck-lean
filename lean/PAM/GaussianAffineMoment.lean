module

public import PAM.GaussianStein
public import PAM.FiniteMomentProducts
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Integral

/-!
# Real powers and moments of an affine Gaussian variable

The analytic estimates concern the actual standard Gaussian integral and real exponents.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.GaussianAffineMoment

/-- All finite moments are preserved by a nonnegative real power of the norm. -/
theorem memLp_norm_rpow_of_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp f q μ) (r : ℝ) (hr : 0 ≤ r)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) : MemLp (fun x ↦ ‖f x‖ ^ r) q μ := by
  by_cases hr0 : r = 0
  · simpa only [hr0, Real.rpow_zero] using (memLp_const (1 : ℝ))
  have hs0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hr (Ne.symm hr0))).ne'
  have h := (hf (q * ENNReal.ofReal r) (ENNReal.mul_ne_top hq (by simp))).norm_rpow_div
    (ENNReal.ofReal r)
  simpa only [ENNReal.toReal_ofReal hr, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv_cancel hs0 (by simp), mul_one] using h

/-- An affine standard Gaussian variable has every finite moment. -/
theorem memLp_affine (a b : ℝ) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun x : ℝ ↦ a + b * x) q (gaussianReal 0 1) :=
  (memLp_const a).add ((memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).const_mul b)

/-- Integrability of every nonnegative real absolute power of an affine Gaussian variable. -/
theorem integrable_abs_rpow (a b r : ℝ) (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ |a + b * x| ^ r) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs] using
    (memLp_norm_rpow_of_all (memLp_affine a b) r hr 1 (by norm_num)).integrable le_rfl

/-- The derivative of a signed real power, including its value at zero. -/
theorem hasDerivAt_signedPower (r : ℝ) (hr : 0 ≤ r) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * |y| ^ r) ((r + 1) * |x| ^ r) x := by
  by_cases hr0 : r = 0
  · simpa only [hr0, Real.rpow_zero, mul_one, zero_add] using hasDerivAt_id' x
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  by_cases hx : x = 0
  · subst x
    simp only [abs_zero, Real.zero_rpow hr0, mul_zero]
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    have ht : Tendsto (fun y : ℝ ↦ |y| ^ r) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow hr0] using
        ((continuous_abs.continuousAt.rpow_const (Or.inr hr)).tendsto.mono_left
          nhdsWithin_le_nhds :
          Tendsto (fun y : ℝ ↦ |y| ^ r) (𝓝[≠] 0) (𝓝 (|0| ^ r)))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y ≠ 0 at hy
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  · have h := (hasDerivAt_id x).mul
      ((hasDerivAt_abs hx).rpow_const (p := r) (Or.inl (abs_ne_zero.mpr hx)))
    convert h using 1
    · ext y
      simp only [Pi.mul_apply, id_eq]
    · simp only [id_eq, one_mul]
      have he : |x| ^ (r - 1) * |x| = |x| ^ r := by
        rw [← Real.rpow_add_one (abs_ne_zero.mpr hx)]
        congr 1
        ring
      rcases lt_or_gt_of_ne hx with hx | hx
      · have hs : (SignType.sign x : ℝ) = -1 := by simp [hx]
        rw [hs]
        simp only [neg_one_mul]
        rw [abs_of_neg hx] at he ⊢
        nlinarith [he]
      · have hs : (SignType.sign x : ℝ) = 1 := by simp [hx]
        rw [hs]
        simp only [one_mul]
        rw [abs_of_pos hx] at he ⊢
        nlinarith [he]

/-- The literal pth absolute Gaussian moment of a shifted and scaled variable. -/
def moment (p a b : ℝ) : ℝ := ∫ x, |a + b * x| ^ p ∂gaussianReal 0 1

/-- Absolute Gaussian moments are nonnegative. -/
theorem moment_nonneg (p a b : ℝ) : 0 ≤ moment p a b :=
  integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- The zero-variance moment is exactly the deterministic real power. -/
theorem moment_zero (p a : ℝ) : moment p a 0 = |a| ^ p := by
  simp [moment]

/-- Differentiation of the actual real absolute moment under the Gaussian integral. -/
theorem hasDerivAt_moment_integral (p : ℝ) (hp : 2 ≤ p) (a b₀ : ℝ) :
    HasDerivAt (moment p a)
      (∫ x, p * |a + b₀ * x| ^ (p - 2) * (a + b₀ * x) * x ∂gaussianReal 0 1) b₀ := by
  let R : ℝ → ℝ := fun x ↦ |a| + (|b₀| + 1) * |x|
  have hR0 (x : ℝ) : 0 ≤ R x := by dsimp [R]; positivity
  have hR : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp R q (gaussianReal 0 1) := by
    intro q hq
    exact (memLp_const |a|).add
      (((memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).norm).const_mul (|b₀| + 1))
  have hRp : MemLp (fun x ↦ R x ^ (p - 1)) 2 (gaussianReal 0 1) := by
    convert memLp_norm_rpow_of_all hR (p - 1) (by linarith) 2 (by norm_num) using 1
    ext x
    rw [Real.norm_eq_abs, abs_of_nonneg (hR0 x)]
  have hbound : Integrable (fun x ↦ p * (R x ^ (p - 1) * |x|))
      (gaussianReal 0 1) := by
    have hprod : MemLp (fun x ↦ R x ^ (p - 1) * |x|) 1 (gaussianReal 0 1) :=
      hRp.mul (r := 1) ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).norm)
    exact (hprod.integrable le_rfl).const_mul p
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun b x : ℝ ↦ |a + b * x| ^ p)
    (F' := fun b x : ℝ ↦ p * |a + b * x| ^ (p - 2) * (a + b * x) * x)
    (bound := fun x ↦ p * (R x ^ (p - 1) * |x|))
    (Metric.ball_mem_nhds b₀ (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (fun _ ↦ by fun_prop))
    (integrable_abs_rpow a b₀ p (by linarith)) (by fun_prop) ?_ hbound ?_).2
  · apply Eventually.of_forall
    intro x b hb
    have hb' : |b - b₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hb
    have hab : |b| ≤ |b₀| + 1 := by
      calc
        |b| = |b - b₀ + b₀| := by congr 1; ring
        _ ≤ |b - b₀| + |b₀| := abs_add_le _ _
        _ ≤ 1 + |b₀| := by linarith
        _ = _ := add_comm _ _
    have hax : |a + b * x| ≤ R x :=
      by
      have hmul := mul_le_mul_of_nonneg_right hab (abs_nonneg x)
      have ha := abs_add_le a (b * x)
      rw [abs_mul] at ha
      dsimp [R]
      linarith
    have he : |a + b * x| ^ (p - 2) * |a + b * x| = |a + b * x| ^ (p - 1) := by
      rw [← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 2 + 1 ≠ 0)]
      congr 1
      ring
    calc
      _ = p * (|a + b * x| ^ (p - 1) * |x|) := by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (a + b * x)) (p - 2))]
        rw [mul_assoc p, he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hax (by linarith)) (abs_nonneg x)) (by linarith)
  · apply Eventually.of_forall
    intro x b _
    simpa only [Function.comp_def, id_eq, one_mul] using
      (hasDerivAt_abs_rpow (a + b * x) (by linarith : 1 < p)).comp b
        (((hasDerivAt_id b).mul_const x).const_add a)

/-- Stein's identity converts the moment derivative to a lower absolute moment. -/
theorem hasDerivAt_moment (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) :
    HasDerivAt (moment p a) (p * (p - 1) * b * moment (p - 2) a b) b := by
  let f : ℝ → ℝ := fun x ↦ (a + b * x) * |a + b * x| ^ (p - 2)
  have hf : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp f q (gaussianReal 0 1) := by
    apply FiniteMomentProducts.memLp_mul (memLp_affine a b)
    intro q hq
    simpa only [Real.norm_eq_abs] using
      memLp_norm_rpow_of_all (memLp_affine a b) (p - 2) (by linarith) q hq
  have hderiv (x : ℝ) :
      HasDerivAt f ((p - 1) * b * |a + b * x| ^ (p - 2)) x := by
    convert (hasDerivAt_signedPower (p - 2) (by linarith) (a + b * x)).comp x
      (((hasDerivAt_id x).const_mul b).const_add a) using 1 <;>
        simp only [Function.comp_def, id_eq, mul_one, f]
    ring
  have hxf : Integrable (fun x ↦ x * f x) (gaussianReal 0 1) :=
    (FiniteMomentProducts.memLp_mul
      (fun q hq ↦ memLp_id_gaussianReal' (μ := 0) (v := 1) q hq) hf 1 (by norm_num)).integrable
        le_rfl
  have hi := GaussianStein.integral_mul_eq_integral_deriv f
    (fun x ↦ (p - 1) * b * |a + b * x| ^ (p - 2)) hderiv
    ((hf 1 (by norm_num)).integrable le_rfl)
    ((integrable_abs_rpow a b (p - 2) (by linarith)).const_mul ((p - 1) * b)) hxf
  have he : (∫ x, p * |a + b * x| ^ (p - 2) * (a + b * x) * x ∂gaussianReal 0 1) =
      p * (p - 1) * b * moment (p - 2) a b := by
    calc
      _ = p * ∫ x, x * f x ∂gaussianReal 0 1 := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall (fun x ↦ by dsimp [f]; ring)
      _ = _ := by rw [hi, integral_const_mul]; dsimp [moment]; ring
  exact (hasDerivAt_moment_integral p hp a b).congr_deriv he

end PAM.GaussianAffineMoment
