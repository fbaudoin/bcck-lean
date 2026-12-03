module

public import PAM.GaussianMultiaffine

/-! # Exact conversion of finite real-p norm comparisons into moments -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PAM.LpMomentComparison

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Finite real-p membership gives genuine integrability of the absolute pth power. -/
theorem integrable_abs_rpow [IsFiniteMeasure μ] {F : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hF : MemLp F (ENNReal.ofReal p) μ) : Integrable (fun ω ↦ |F ω| ^ p) μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    hF.integrable_norm_rpow'

/-- The actual absolute moment is the pth power of its finite real Lp norm. -/
theorem integral_abs_rpow_eq {F : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hF : MemLp F (ENNReal.ofReal p) μ) :
    (∫ ω, |F ω| ^ p ∂μ) = lpNorm F (ENNReal.ofReal p) μ ^ p := by
  rw [lpNorm_eq_integral_norm_rpow_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) (by simp) hF.aestronglyMeasurable]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le]
  rw [← Real.rpow_mul (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- A sharp Lp-to-L2 norm comparison retains the exact second-moment power. -/
theorem moment_le_secondMoment_rpow {F H : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hF : MemLp F (ENNReal.ofReal p) μ) (hH : MemLp H 2 μ)
    (h : lpNorm F (ENNReal.ofReal p) μ ≤ lpNorm H 2 μ) :
    (∫ ω, |F ω| ^ p ∂μ) ≤ (∫ ω, H ω ^ 2 ∂μ) ^ (p / 2) := by
  rw [integral_abs_rpow_eq hp hF, ← GaussianMultiaffine.lpNorm_two_sq hH,
    ← Real.rpow_two, ← Real.rpow_mul lpNorm_nonneg,
    show (2 : ℝ) * (p / 2) = p by ring]
  exact Real.rpow_le_rpow lpNorm_nonneg h hp.le

/-- Raising a squared nonnegative prefactor to p/2 recovers its exact pth power. -/
theorem square_rpow (a : ℝ) (ha : 0 ≤ a) (p : ℝ) : (a ^ 2) ^ (p / 2) = a ^ p := by
  rw [← Real.rpow_two, ← Real.rpow_mul ha]
  congr 1
  ring

/-- The exponential second-moment constant has exactly the requested pth-moment normalization. -/
theorem exp_bound_rpow (a : ℝ) (ha : 0 ≤ a) (b p : ℝ) :
    (a ^ 2 * Real.exp b) ^ (p / 2) = a ^ p * Real.exp (b * p / 2) := by
  rw [Real.mul_rpow (sq_nonneg a) (Real.exp_pos b).le, square_rpow a ha,
    ← Real.exp_mul]
  congr 2
  ring

/-- The strict-renewal denominator retains its original inverse power after conversion. -/
theorem renewal_bound_rpow (a : ℝ) (ha : 0 ≤ a) (b d p : ℝ) (hd : 0 < d) :
    (a ^ 2 * Real.exp b / d) ^ (p / 2) =
      a ^ p * d ^ (-p / 2) * Real.exp (p * b / 2) := by
  rw [Real.div_rpow (mul_nonneg (sq_nonneg a) (Real.exp_pos b).le) hd.le,
    exp_bound_rpow a ha]
  rw [show -p / 2 = -(p / 2) by ring, Real.rpow_neg hd.le, div_eq_mul_inv]
  rw [show b * p / 2 = p * b / 2 by ring]
  ring

end PAM.LpMomentComparison
