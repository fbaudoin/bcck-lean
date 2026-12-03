module
public import BCCK.GasketCanonicalHeat
public import BCCK.GasketHeatPointwiseUpper
public import BCCK.HeatKernelOperatorSymmetry
public import BCCK.L2BoundedMultiplier

/-! # Two-ball averages and indicator pairings for the canonical gasket heat -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketBallHeatPairing
open GasketDilationSpace GasketNormalizedMeasure GasketHeatEvaluation

local notation "μ" => normalized
local notation "B" => GasketBallVolume.ball
local notation "S" => GasketCanonicalSemigroup.semigroup

/-- The original (L^2) class of the literal indicator of a positive-radius intrinsic ball. -/
def ballIndicator (x : Space) (r : ℝ) (hr : 0 < r) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (ball_measurable x r) (ball_finite x r hr) 1

theorem ballIndicator_ae (x : Space) (r : ℝ) (hr : 0 < r) :
    (ballIndicator x r hr : Space → ℝ) =ᵐ[μ] (B x r).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

theorem norm_ballIndicator (x : Space) (r : ℝ) (hr : 0 < r) :
    ‖ballIndicator x r hr‖ = Real.sqrt ((μ).real (B x r)) := by
  rw [ballIndicator, norm_indicatorConstLp (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp [Measure.real, one_div]

theorem norm_ballIndicator_pos (x : Space) (r : ℝ) (hr : 0 < r) :
    0 < ‖ballIndicator x r hr‖ := by
  rw [norm_ballIndicator]
  exact Real.sqrt_pos.mpr (ENNReal.toReal_pos (ball_pos x r hr) (ball_finite x r hr))

/-- The kernel integral over the two original balls is the actual heat pairing. -/
theorem indicator_pairing (t : ℝ) (ht : 0 < t) (x y : Space) (r : ℝ) (hr : 0 < r) :
    inner ℝ ((S).operator t.toNNReal (ballIndicator y r hr)) (ballIndicator x r hr) =
      ∫ a in B x r, ∫ b in B y r, GasketCanonicalHeat.kernel t a b ∂μ ∂μ :=
  HeatKernelOperatorSymmetry.indicator_pairing μ (GasketCanonicalHeat.kernel t)
    ((S).operator t.toNNReal) (GasketHeatKernel.operator_ae S t ht) (B x r) (B y r)
    (ball_measurable x r) (ball_measurable y r) (ball_finite x r hr) (ball_finite y r hr)

/-- Normalization by the two exact indicator norms gives the iterated kernel average. -/
theorem normalizedAverage_eq (t : ℝ) (ht : 0 < t) (x y : Space) (r : ℝ) (hr : 0 < r) :
    GasketHeatPointwiseUpper.normalizedAverage S t x y r =
      inner ℝ ((S).operator t.toNNReal (ballIndicator y r hr)) (ballIndicator x r hr) /
        (‖ballIndicator x r hr‖ * ‖ballIndicator y r hr‖) := by
  change (∫ a in B x r, ∫ b in B y r, GasketCanonicalHeat.kernel t a b ∂μ ∂μ) /
    Real.sqrt ((μ).real (B x r) * (μ).real (B y r)) = _
  rw [indicator_pairing t ht, norm_ballIndicator, norm_ballIndicator,
    Real.sqrt_mul (x := (μ).real (B x r)) ENNReal.toReal_nonneg]

/-- A multiplier bound on the ball controls the norm of the multiplied indicator. -/
theorem norm_weighted_ballIndicator_le (g : Space →ᵇ ℝ) (x : Space) (r : ℝ) (hr : 0 < r)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ z ∈ B x r, ‖g z‖ ≤ C) :
    ‖L2BoundedMultiplier.operator μ g (ballIndicator x r hr)‖ ≤
      C * ‖ballIndicator x r hr‖ := by
  rw [← Real.norm_of_nonneg hC, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [L2BoundedMultiplier.operator_ae μ g (ballIndicator x r hr),
    Lp.coeFn_smul C (ballIndicator x r hr), ballIndicator_ae x r hr] with z hgz hcz hz
  rw [hgz, hcz, Pi.smul_apply, smul_eq_mul, hz, norm_mul, norm_mul, Real.norm_of_nonneg hC]
  by_cases hmem : z ∈ B x r
  · simpa only [indicator_of_mem hmem, norm_one, mul_one] using h z hmem
  · simp only [indicator_of_notMem hmem, norm_zero, mul_zero, le_rfl]

end BCCK.GasketBallHeatPairing
