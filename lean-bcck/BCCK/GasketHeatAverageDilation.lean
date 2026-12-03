module
public import BCCK.GasketCanonicalPointwiseUpper
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact measured dilation of the canonical heat averages -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatAverageDilation
open GasketDilationSpace GasketNormalizedMeasure GasketIntrinsicMetric
open GasketHeatEvaluation GasketHeatPointwiseUpper

local notation "μ" => normalized
local notation "B" => GasketBallVolume.ball
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "p" => GasketCanonicalHeat.kernel

theorem ball_preimage (n : ℤ) (x : Space) (r : ℝ) :
    dilation n ⁻¹' B (dilation n x) ((2:ℝ)^n*r) = B x r := by
  ext z
  change distance (dilation n z) (dilation n x) < (2:ℝ)^n*r ↔ distance z x < r
  rw [distance_dilation,mul_lt_mul_iff_of_pos_left (by positivity : (0:ℝ)<(2:ℝ)^n)]

theorem ball_image (n : ℤ) (x : Space) (r : ℝ) :
    dilation n '' B x r = B (dilation n x) ((2:ℝ)^n*r) := by
  rw [← ball_preimage n x r, image_preimage_eq _ (dilation n).surjective]

theorem ball_setIntegral (n : ℤ) (x : Space) (r : ℝ) (f : Space → ℝ) :
    (∫ z in B (dilation n x) ((2:ℝ)^n*r), f z ∂μ) =
      (3:ℝ)^n * ∫ z in B x r, f (dilation n z) ∂μ := by
  calc
    _ = ∫ z in B (dilation n x) ((2:ℝ)^n*r), f z
        ∂(ENNReal.ofReal ((3:ℝ)^n) • normalized.map (dilation n)) := by
          rw [← dilation_measure n]
    _ = _ := by
      rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, (dilation n).measurableEmbedding.setIntegral_map,
        ball_preimage]

theorem ball_real (n : ℤ) (x : Space) (r : ℝ) :
    (μ).real (B (dilation n x) ((2:ℝ)^n*r)) = (3:ℝ)^n * (μ).real (B x r) := by
  unfold Measure.real
  rw [← ball_image,image_mass,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

theorem kernelAverage_dilation (n : ℤ) (t : ℝ) (ht : 0 < t) (x y : Space) (r : ℝ) :
    normalizedAverage S ((5:ℝ)^n*t) (dilation n x) (dilation n y) ((2:ℝ)^n*r) =
      normalizedAverage S t x y r := by
  unfold normalizedAverage
  simp only [show GasketHeatKernel.kernel S = p from rfl]
  have hn : 0 < (3:ℝ)^n := by positivity
  have hi : (∫ a in B (dilation n x) ((2:ℝ)^n*r), ∫ b in B (dilation n y) ((2:ℝ)^n*r),
        p ((5:ℝ)^n*t) a b ∂μ ∂μ) =
      (3:ℝ)^n * ∫ a in B x r, ∫ b in B y r, p t a b ∂μ ∂μ := by
    rw [ball_setIntegral]
    congr 1
    apply setIntegral_congr_fun (ball_measurable x r)
    intro a _
    dsimp only
    rw [ball_setIntegral]
    simp only [GasketCanonicalHeat.dilation_identity n t ht]
    rw [integral_const_mul,← mul_assoc,← zpow_add₀ (by norm_num : (3:ℝ) ≠ 0),
      add_neg_cancel,zpow_zero,one_mul]
  rw [hi,ball_real,ball_real]
  have h : (3:ℝ)^n * (μ).real (B x r) * ((3:ℝ)^n * (μ).real (B y r)) =
      ((3:ℝ)^n)^2 * ((μ).real (B x r)*(μ).real (B y r)) := by ring
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hn.le,
    mul_div_mul_left _ _ hn.ne']

end BCCK.GasketHeatAverageDilation
