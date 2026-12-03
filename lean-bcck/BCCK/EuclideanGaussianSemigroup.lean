module
public import BCCK.EuclideanGaussianSource
public import BCCK.HeatSemigroupDataOfKernel
public import BCCK.HeatL2C0

/-! # The actual Euclidean Gaussian heat semigroup -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianSemigroup

open EuclideanGaussianHeat EuclideanGaussianSource

variable (n : ℕ)

local notation "μ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n

/-- The upper constant is fixed independently of times and points. -/
def upperConstant : ℝ := ((subgaussian n).choose_spec).choose

local notation "c" => (subgaussian n).choose
local notation "C" => upperConstant n
local notation "D" => EuclideanSourceGeometry.coefficient n
local notation "ρ" => (n : ℝ)/2

private theorem bounds :
    0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : Space n,
      c * t ^ (-ρ) * Real.exp (-(C*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) ≤ p t x y ∧
      p t x y ≤ C * t ^ (-ρ) * Real.exp (-(c*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) := by
  obtain ⟨hc,hC,h⟩ := (subgaussian n).choose_spec.choose_spec
  refine ⟨hc,hC,fun t ht x y ↦ ?_⟩
  simpa only [upperConstant, sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht, neg_div] using h t ht x y

theorem uniform_upper : ∀ t > 0, ∀ x y : Space n, p t x y ≤ C * t^(-ρ) :=
  SubGaussianKernelBounds.uniform_upper p ρ 2 c C (bounds n).1.le (bounds n).2.1.le
    (fun t ht x y ↦ ((bounds n).2.2 t ht x y).2)

theorem orbit_continuous :
    HeatLaplaceResolvent.OrbitContinuous μ p (properties n).measurable
      (properties n).nonneg (properties n).mass (properties n).symmetric ρ C (uniform_upper n) := by
  obtain ⟨hc,hC,h⟩ := bounds n
  exact HeatL2C0.continuous_orbit_of_ahlfors μ p (properties n).measurable
    (properties n).mass (properties n).symmetric (properties n).chapman
    0 n 2 D D c C (EuclideanSourceGeometry.coefficient_pos n) (by norm_num) hc hC
    (fun x R hR ↦ (EuclideanSourceGeometry.volume_ball n x R hR).ge)
    (fun x R hR ↦ (EuclideanSourceGeometry.volume_ball n x R hR).le)
    (fun t ht x y ↦ (h t ht x y).1) (fun t ht x y ↦ (h t ht x y).2)

/-- The Euclidean data use the actual Gaussian operators and closed generator. -/
def semigroup : SourceHeatKernelProperties.SemigroupData μ p :=
  HeatSemigroupDataOfKernel.semigroup μ p (properties n) ρ C (uniform_upper n) (orbit_continuous n)

end BCCK.EuclideanGaussianSemigroup
