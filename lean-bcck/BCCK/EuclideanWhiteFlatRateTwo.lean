module

public import BCCK.EuclideanGaussianSource
public import BCCK.EuclideanGaussianHeatBounds
public import BCCK.FlatWhiteSecondMoment
public import BCCK.HalfPowerEnergySeries

/-! # The exact second Lyapunov exponent for the original Euclidean white field -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace BCCK.EuclideanWhiteFlatRateTwo

open EuclideanGaussianHeat EuclideanGaussianSource

local notation "X" => Space 1
local notation "μ" => (volume : Measure X)
local notation "p" => sourceKernel 1
local notation "k" => properties 1

/-- The exact variance-`2t` heat prefactor in dimension one. -/
def heatConstant : ℝ := (Real.sqrt (4*Real.pi))⁻¹

private theorem heatConstant_pos : 0 < heatConstant := by
  unfold heatConstant
  positivity

private theorem diagonal (t : ℝ) (ht : 0 < t) (x : X) :
    p t x x = heatConstant*t^(-(1/2:ℝ)) := by
  rw [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht, power_formula t ht x x]
  simp only [Nat.cast_one, pow_one, dist_self, zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, neg_div, heatConstant]

/-- The actual squared heat row has this coefficient at the inverse square-root lag. -/
def doubledConstant : ℝ := heatConstant * (2:ℝ)^(-(1/2:ℝ))

private theorem doubledConstant_nonneg : 0 ≤ doubledConstant :=
  mul_nonneg heatConstant_pos.le (Real.rpow_nonneg (by norm_num) _)

private theorem diagonal_double (t : ℝ) (ht : 0 < t) (x : X) :
    p (2*t) x x = doubledConstant*t^((1/2:ℝ)-1) := by
  rw [diagonal (2*t) (mul_pos two_pos ht) x, Real.mul_rpow (by norm_num) ht.le,
    doubledConstant, show (1/2:ℝ)-1 = -(1/2:ℝ) by ring, mul_assoc]

/-- The normalization retains the generator `Δ` and unit white covariance. -/
theorem coefficient_sq (β : ℝ) :
    (β^2*doubledConstant*Real.Gamma (1/2))^2 = β^4/8 := by
  have hC : heatConstant^2 = (4*Real.pi)⁻¹ := by
    rw [heatConstant, inv_pow, Real.sq_sqrt (by positivity)]
  have hB : ((2:ℝ)^(-(1/2:ℝ)))^2 = (2:ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_pow,
      Real.sq_sqrt (by norm_num)]
  have hA : doubledConstant^2 = (4*Real.pi)⁻¹ * (2:ℝ)⁻¹ := by
    rw [doubledConstant, mul_pow, hC, hB]
  rw [mul_pow, mul_pow, hA, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  field_simp [Real.pi_pos.ne']; ring

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (β : ℝ) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (u : WhiteMildCompetitor.Solution μ p (k).measurable D basis (fun _ ↦ 1) β)

local notation "z" => (β^2*doubledConstant*Real.Gamma (1/2))

/-- Every original white mild field with flat data has the exact second-moment series. -/
theorem moment_series (T : ℝ≥0) (hT : 0 < (T:ℝ)) (x : X) :
    HasSum (fun n ↦ FlatWhitePower.coefficient (1/2) z n T)
      (∫ ω, u.value ((T,x),ω)^2 ∂Q) :=
  FlatWhiteSecondMoment.hasSum μ p k (1/2) heatConstant
    (fun t ht x ↦ (diagonal t ht x).le) (by norm_num) heatConstant_pos.le
    β D basis u (1/2) doubledConstant (by norm_num) doubledConstant_nonneg diagonal_double T hT x

/-- For the exact supplied normalization, the second rate is β⁴/8.
This is the (p=2) specialization of the paper's flat-line rate. -/
theorem rate (x : X) :
    Tendsto (fun t : ℝ ↦ Real.log (∫ ω, u.value ((t.toNNReal,x),ω)^2 ∂Q)/t)
      atTop (𝓝 (β^4/8)) := by
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg (sq_nonneg _) doubledConstant_nonneg)
    (Real.Gamma_pos_of_pos (by norm_num)).le
  rw [← coefficient_sq β]
  apply HalfPowerEnergySeries.rate z hz
  intro t ht
  simpa only [Real.coe_toNNReal t ht.le] using
    moment_series β D basis u t.toNNReal
      (by simpa only [Real.coe_toNNReal t ht.le] using ht) x

end BCCK.EuclideanWhiteFlatRateTwo
