module
public import BCCK.GasketRegularDirichletForm
public import BCCK.GasketLocalResistance
public import BCCK.GasketDimensions
public import BCCK.ClosedFormEvaluation

/-! # Genuine point evaluation on the normalized gasket form -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal BCCK.GasketDilationSpace
noncomputable section
namespace BCCK.GasketHeatEvaluation
open GasketDilationSpace GasketNormalizedMeasure GasketRegularDirichletForm GasketLocalResistance

local notation "μ" => normalized
local notation "D" => GasketEnergyHilbert.Domain
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion
local notation "B" => GasketBallVolume.ball
local notation "d" => GasketIntrinsicMetric.distance

/-- The literal intrinsic distance is continuous in the original Euclidean topology. -/
theorem distance_left_continuous (x : Space) : Continuous (d x) := by
  obtain ⟨C,hC,h⟩ := GasketMetricComparison.comparable
  apply Metric.continuous_iff.mpr
  intro y ε hε
  refine ⟨ε/C,div_pos hε hC,?_⟩
  intro z hz
  rw [Real.dist_eq]
  have hp : |d x z - d x y| ≤ d z y := by
    apply abs_le.mpr
    constructor
    · linarith [GasketIntrinsicMetric.distance_triangle x z y]
    · linarith [GasketIntrinsicMetric.distance_triangle x y z,
        GasketIntrinsicMetric.distance_comm y z]
  have he : C*dist z y < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hz
  exact hp.trans_lt ((h z y).2.trans_lt he)

theorem ball_measurable (x : Space) (r : ℝ) : MeasurableSet (B x r) := by
  have h : B x r = (d x) ⁻¹' Iio r := by
    ext y
    change d y x < r ↔ d x y < r
    rw [GasketIntrinsicMetric.distance_comm y x]
  rw [h]
  exact (distance_left_continuous x).measurable measurableSet_Iio

theorem ball_pos (x : Space) (r : ℝ) (hr : 0 < r) : μ (B x r) ≠ 0 := by
  obtain ⟨c,C,hc,_,h⟩ := GasketBallVolume.ahlfors
  exact ((ENNReal.ofReal_pos.mpr (mul_pos hc (Real.rpow_pos_of_pos hr _))).trans_le
    (h x r hr).1).ne'

theorem ball_finite (x : Space) (r : ℝ) (hr : 0 < r) : μ (B x r) ≠ ∞ := by
  obtain ⟨c,C,_,_,h⟩ := GasketBallVolume.ahlfors
  exact ((h x r hr).2.trans_lt ENNReal.ofReal_lt_top).ne

/-- Point evaluation of the actual continuous representative is linear. -/
def linearEval (x : Space) : D →ₗ[ℝ] ℝ where
  toFun u := values u x
  map_add' u v := congrFun (values.map_add u v) x
  map_smul' c u := congrFun (values.map_smul c u) x

theorem linearEval_ae (u : D) : (j u : Space → ℝ) =ᵐ[μ] fun x ↦ linearEval x u := by
  obtain ⟨hm,_,_,he⟩ := GasketInfiniteEnergyDomain.representative_spec (GasketEnergyHilbert.toSubmodule u)
  exact (show hm.toLp (values u) = j u from he) ▸ hm.coeFn_toLp

private theorem values_continuous (u : D) : Continuous (values u) :=
  (GasketInfiniteEnergyDomain.representative_spec (GasketEnergyHilbert.toSubmodule u)).choose_spec.1

private theorem values_finite (u : D) : GasketInfiniteEnergy.energy (values u) < ∞ :=
  (GasketInfiniteEnergyDomain.representative_spec (GasketEnergyHilbert.toSubmodule u)).choose_spec.2.1

theorem exponent_eq : resistanceExponent = GasketDimensions.walk - GasketDimensions.hausdorff :=
  resistanceExponent_eq_dimension_difference

/-- The exact resistance coefficient used for ball evaluation. -/
def coefficient (r : ℝ) : ℝ := resistanceConstant * r^(resistanceExponent/2)

theorem coefficient_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ coefficient r :=
  mul_nonneg resistanceConstant_pos.le (Real.rpow_nonneg hr _)

theorem oscillation_energy (r : ℝ) (hr : 0 < r) (x y : Space) (hy : y ∈ B x r) (u : D) :
    |linearEval x u - linearEval y u| ≤ coefficient r * Real.sqrt (E u u) := by
  rw [GasketRegularDirichletForm.diagonal]
  have h : d x y ≤ r := by
    rw [GasketIntrinsicMetric.distance_comm x y]
    exact (show d y x < r from hy).le
  exact oscillation_intrinsic_power (values u) (values_continuous u) (values_finite u) r hr x y h

theorem sqrt_energy_le_norm (u : D) : Real.sqrt (E u u) ≤ ‖u‖ := by
  rw [GasketRegularDirichletForm.diagonal, ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (GasketEnergyHilbertComplete.quadratic_le_norm_sq u)

theorem oscillation_unit_norm (x y : Space) (hy : y ∈ B x 1) (u : D) :
    |linearEval x u - linearEval y u| ≤ coefficient 1 * ‖u‖ :=
  (oscillation_energy 1 zero_lt_one x y hy u).trans
    (mul_le_mul_of_nonneg_left (sqrt_energy_le_norm u) (coefficient_nonneg 1 zero_le_one))

/-- The actual bounded evaluation operator, constructed on intrinsic unit balls. -/
abbrev evaluation : Space → D →L[ℝ] ℝ :=
  ClosedFormEvaluation.evaluation μ j linearEval linearEval_ae (fun x ↦ B x 1)
    (fun _ ↦ coefficient 1) (fun x ↦ ball_measurable x 1)
    (fun x ↦ ball_pos x 1 zero_lt_one) (fun x ↦ ball_finite x 1 zero_lt_one)
    oscillation_unit_norm

theorem evaluation_ae (u : D) : (j u : Space → ℝ) =ᵐ[μ] fun x ↦ evaluation x u :=
  linearEval_ae u

theorem continuous_evaluation : Continuous evaluation := by
  apply ClosedFormEvaluation.continuous_evaluation_of_eventually
  intro x ε hε
  have hc : Continuous (fun y ↦ coefficient (d x y)) := by
    unfold coefficient
    exact continuous_const.mul ((distance_left_continuous x).rpow_const
      (fun _ ↦ Or.inr (half_pos resistanceExponent_pos).le))
  have hz : coefficient (d x x) = 0 := by
    rw [GasketIntrinsicMetric.distance_self, coefficient,
      Real.zero_rpow (half_pos resistanceExponent_pos).ne', mul_zero]
  have hε' : coefficient (d x x) < ε := by rw [hz]; exact hε
  have hnear : ∀ᶠ y in 𝓝 x, coefficient (d x y) < ε :=
    hc.continuousAt.eventually (eventually_lt_nhds hε')
  filter_upwards [hnear] with y hy u
  have hnd : 0 ≤ d x y := ENNReal.toReal_nonneg
  have h := pair_intrinsic_power (values u) (values_continuous u) (values_finite u) x y
  rw [← GasketRegularDirichletForm.diagonal] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (sqrt_energy_le_norm u)
    (coefficient_nonneg _ hnd)).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg u)))

end BCCK.GasketHeatEvaluation
