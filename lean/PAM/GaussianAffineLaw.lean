module

public import PAM.GaussianAffineSharp

/-!
# Sharp affine Gaussian bounds under an actual law

The variance can vanish. No sign restriction on correlations is introduced by projection
onto a real Gaussian variable. These estimates concern affine functions, not general chaoses.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace PAM.GaussianAffineLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Ω → ℝ} {v : ℝ≥0}

/-- Scaling a standard Gaussian realizes every centered real Gaussian variance, including zero. -/
theorem hasLaw_scaled_standard (v : ℝ≥0) :
    HasLaw (fun x : ℝ ↦ Real.sqrt v * x) (gaussianReal 0 v) (gaussianReal 0 1) := by
  have h : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨by fun_prop, by simp⟩
  have he : NNReal.mk ((Real.sqrt (v : ℝ)) ^ 2) (sq_nonneg _) * 1 = v := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mk, mul_one,
      Real.sq_sqrt v.coe_nonneg]
  simpa only [mul_zero, he, id_eq] using gaussianReal_const_mul h (Real.sqrt v)

/-- Every affine function of the actual Gaussian variable has all finite moments. -/
theorem memLp_affine (hX : HasLaw X (gaussianReal 0 v) μ) (a b : ℝ)
    (q : ℝ≥0∞) (hq : q ≠ ⊤) : MemLp (fun ω ↦ a + b * X ω) q μ :=
  (gaussianReal_const_add (gaussianReal_const_mul hX b) a).memLp
    (memLp_id_gaussianReal' q hq)

/-- The exact p-1 affine bound transfers to an actual Gaussian variable with any variance. -/
theorem integral_abs_rpow_le (hX : HasLaw X (gaussianReal 0 v) μ)
    (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) :
    (∫ ω, |a + b * X ω| ^ p ∂μ) ≤
      (a ^ 2 + (p - 1) * b ^ 2 * v) ^ (p / 2) := by
  calc
    _ = ∫ x : ℝ, |a + b * x| ^ p ∂gaussianReal 0 v :=
      hX.integral_comp (by fun_prop)
    _ = GaussianAffineMoment.moment p a (b * Real.sqrt v) := by
      rw [← (hasLaw_scaled_standard v).integral_comp
        (f := fun x : ℝ ↦ |a + b * x| ^ p) (by fun_prop)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x ↦ by
        simp only [Function.comp_apply]
        congr 2
        ring)
    _ ≤ _ := by
      convert GaussianAffineSharp.moment_le p hp a (b * Real.sqrt v) using 1
      rw [mul_pow, Real.sq_sqrt v.coe_nonneg]
      congr 1
      ring

/-- The scalar Gaussian second moment retains its original mean and variance. -/
theorem integral_sq_gaussianReal (a : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal a v) = a ^ 2 + v := by
  have h := variance_eq_sub
    (memLp_id_gaussianReal' (μ := a) (v := v) 2 (by norm_num))
  rw [variance_id_gaussianReal] at h
  simp only [id_eq, Pi.pow_apply] at h
  rw [integral_id_gaussianReal] at h
  linarith

/-- The actual affine second moment is the exact quadratic covariance expression. -/
theorem integral_affine_sq (hX : HasLaw X (gaussianReal 0 v) μ) (a b : ℝ) :
    (∫ ω, (a + b * X ω) ^ 2 ∂μ) = a ^ 2 + b ^ 2 * v := by
  have hY := gaussianReal_const_add (gaussianReal_const_mul hX b) a
  calc
    _ = ∫ y : ℝ, y ^ 2
        ∂gaussianReal (b * 0 + a) (NNReal.mk (b ^ 2) (sq_nonneg _) * v) :=
      hY.integral_comp (by fun_prop)
    _ = _ := by
      rw [integral_sq_gaussianReal]
      simp only [mul_zero, zero_add, NNReal.coe_mul, NNReal.coe_mk]

/-- Sharp affine Lp control on the actual sample space. -/
theorem eLpNorm_affine_le (hX : HasLaw X (gaussianReal 0 v) μ)
    (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) :
    eLpNorm (fun ω ↦ a + b * X ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.sqrt (a ^ 2 + (p - 1) * b ^ 2 * v)) := by
  have hp0 : 0 < p := by linarith
  rw [(memLp_affine hX a b (ENNReal.ofReal p) (by simp)).eLpNorm_eq_integral_rpow_norm
    (ne_of_gt (ENNReal.ofReal_pos.mpr hp0)) (by simp)]
  simp only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  have hp1 : 0 ≤ p - 1 := by linarith
  have hS : 0 ≤ a ^ 2 + (p - 1) * b ^ 2 * (v : ℝ) := by positivity
  calc
    _ ≤ ((a ^ 2 + (p - 1) * b ^ 2 * v) ^ (p / 2)) ^ p⁻¹ :=
      Real.rpow_le_rpow (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
        (integral_abs_rpow_le hX p hp a b) (inv_nonneg.mpr hp0.le)
    _ = _ := by
      rw [← Real.rpow_mul hS, Real.sqrt_eq_rpow]
      congr 1
      field_simp

/-- The input L2 norm is the exact original mean/variance expression. -/
theorem eLpNorm_affine_two (hX : HasLaw X (gaussianReal 0 v) μ) (a b : ℝ) :
    eLpNorm (fun ω ↦ a + b * X ω) 2 μ =
      ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2 * v)) := by
  rw [(memLp_affine hX a b 2 (by norm_num)).eLpNorm_eq_integral_rpow_norm
    (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [integral_affine_sq hX a b, Real.sqrt_eq_rpow]
  congr 1
  congr 1
  norm_num

/-- Sharp real-p hypercontractive comparison on the affine Gaussian subspace.
The constant term is preserved, and the covariance may be degenerate. -/
theorem affine_hypercontractive (hX : HasLaw X (gaussianReal 0 v) μ)
    (p : ℝ) (hp : 2 ≤ p) (a b c : ℝ) (hc : (p - 1) * c ^ 2 ≤ 1) :
    eLpNorm (fun ω ↦ a + c * b * X ω) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω ↦ a + b * X ω) 2 μ := by
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (a ^ 2 + (p - 1) * (c * b) ^ 2 * v)) :=
      eLpNorm_affine_le hX p hp a (c * b)
    _ ≤ ENNReal.ofReal (Real.sqrt (a ^ 2 + b ^ 2 * v)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      have h := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg b) v.coe_nonneg)
      nlinarith
    _ = _ := (eLpNorm_affine_two hX a b).symm

end PAM.GaussianAffineLaw
