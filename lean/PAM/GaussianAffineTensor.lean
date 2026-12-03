module

public import PAM.GaussianAffineLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-!
# A real-p Gaussian tensorization step

One independent Gaussian coordinate can be added with the exact coefficient p-1.
The coefficient functions may depend on an arbitrary retained probability space.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace PAM.GaussianAffineTensor

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
/-- Squaring a function halves its norm exponent and squares its real Lp norm. -/
theorem lpNorm_square (f : Ω → ℝ) (hf : AEStronglyMeasurable f ν)
    (p : ℝ) (hp : 0 < p) :
    lpNorm (fun x ↦ f x ^ 2) (ENNReal.ofReal (p / 2)) ν =
      lpNorm f (ENNReal.ofReal p) ν ^ 2 := by
  have he : ENNReal.ofReal (p / 2) * ENNReal.ofReal 2 = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have h := eLpNorm_norm_rpow (p := ENNReal.ofReal (p / 2)) f hf (by norm_num : (0 : ℝ) < 2)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, he, ENNReal.rpow_two] at h
  simpa only [toReal_eLpNorm, ENNReal.toReal_pow] using congrArg ENNReal.toReal h

/-- Finite-moment coefficients give genuine finite moments after adding an independent Gaussian. -/
theorem memLp_affine_prod {g h : Ω → ℝ}
    (hg : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp g q ν)
    (hh : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp h q ν)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun z : Ω × ℝ ↦ g z.1 + h z.1 * z.2) q (ν.prod (gaussianReal 0 1)) := by
  have hg' (q : ℝ≥0∞) (hq : q ≠ ⊤) := (hg q hq).comp_fst (gaussianReal 0 1)
  have hh' (q : ℝ≥0∞) (hq : q ≠ ⊤) := (hh q hq).comp_fst (gaussianReal 0 1)
  have hx (q : ℝ≥0∞) (hq : q ≠ ⊤) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).comp_snd ν
  exact (hg' q hq).add (FiniteMomentProducts.memLp_mul hh' hx q hq)

/-- Adding one independent Gaussian coordinate has the exact real-p tensor estimate. -/
theorem lpNorm_affine_prod_sq_le {g h : Ω → ℝ}
    (hg : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp g q ν)
    (hh : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp h q ν)
    (p : ℝ) (hp : 2 ≤ p) :
    lpNorm (fun z : Ω × ℝ ↦ g z.1 + h z.1 * z.2) (ENNReal.ofReal p)
        (ν.prod (gaussianReal 0 1)) ^ 2 ≤
      lpNorm g (ENNReal.ofReal p) ν ^ 2 + (p - 1) * lpNorm h (ENNReal.ofReal p) ν ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hq0 : 0 < p / 2 := by positivity
  let q := ENNReal.ofReal (p / 2)
  let F : Ω × ℝ → ℝ := fun z ↦ g z.1 + h z.1 * z.2
  let S : Ω → ℝ := fun x ↦ g x ^ 2 + (p - 1) * h x ^ 2
  have hS0 (x : Ω) : 0 ≤ S x := by dsimp [S]; positivity
  have hdiv : ENNReal.ofReal p / 2 = q := by
    dsimp [q]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hgs : MemLp (fun x ↦ g x ^ 2) q ν := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, hdiv] using
      (hg (ENNReal.ofReal p) (by simp)).norm_rpow_div 2
  have hhs : MemLp (fun x ↦ h x ^ 2) q ν := by
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, hdiv] using
      (hh (ENNReal.ofReal p) (by simp)).norm_rpow_div 2
  have hS : MemLp S q ν := hgs.add (hhs.const_mul (p - 1))
  have hSp : Integrable (fun x ↦ S x ^ (p / 2)) ν := by
    have h := hS.integrable_norm_rpow'
    simpa only [q, ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs,
      abs_of_nonneg (hS0 _)] using h
  have hFp : Integrable (fun z ↦ |F z| ^ p) (ν.prod (gaussianReal 0 1)) := by
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      (memLp_affine_prod hg hh (ENNReal.ofReal p) (by simp)).integrable_norm_rpow'
  have hF_norm : lpNorm F (ENNReal.ofReal p) (ν.prod (gaussianReal 0 1)) ^ 2 =
      (∫ x, ∫ z, |g x + h x * z| ^ p ∂gaussianReal 0 1 ∂ν) ^ (2 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp0))
      (by simp) (memLp_affine_prod hg hh (ENNReal.ofReal p) (by simp)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
    rw [← Real.rpow_two, ← Real.rpow_mul
      (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)), integral_prod _ hFp]
    congr 1
    ring
  have hS_norm : lpNorm S q ν = (∫ x, S x ^ (p / 2) ∂ν) ^ (2 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq0)) (by simp) hS.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs,
      abs_of_nonneg (hS0 _)]
    congr 1
    field_simp
  have hint : (∫ x, ∫ z, |g x + h x * z| ^ p ∂gaussianReal 0 1 ∂ν) ≤
      ∫ x, S x ^ (p / 2) ∂ν := by
    apply integral_mono_of_nonneg
      (Eventually.of_forall (fun _ ↦ integral_nonneg
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))) hSp
    exact Eventually.of_forall (fun x ↦ GaussianAffineSharp.moment_le p hp (g x) (h x))
  calc
    _ ≤ lpNorm S q ν := by
      rw [hF_norm, hS_norm]
      exact Real.rpow_le_rpow (integral_nonneg (fun _ ↦ integral_nonneg
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))) hint (by positivity)
    _ ≤ lpNorm (fun x ↦ g x ^ 2) q ν +
        lpNorm ((p - 1) • (fun x ↦ h x ^ 2)) q ν :=
      lpNorm_add_le hgs (by dsimp [q]; exact ENNReal.one_le_ofReal.mpr (by linarith))
    _ = _ := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hp1,
        lpNorm_square g (hg 1 (by norm_num)).aestronglyMeasurable p hp0,
        lpNorm_square h (hh 1 (by norm_num)).aestronglyMeasurable p hp0]

end PAM.GaussianAffineTensor
