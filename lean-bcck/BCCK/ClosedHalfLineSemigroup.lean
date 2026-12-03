module
public import BCCK.ClosedHalfLineChapman

/-! # The continuous reflected Gaussian semigroup and its original heat bounds -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineHeatKernel

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity ClosedHalfLineLebesgue
local notation "X" => HalfLine
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "q" => imageKernel
local notation "p" => EuclideanGaussianSource.sourceKernel 1
theorem exists_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : X,
      c * t ^ (-((1:ℝ)/2)) * Real.exp (-(C*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) ≤ q t x y ∧
      q t x y ≤ C * t ^ (-((1:ℝ)/2)) *
        Real.exp (-(c*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) := by
  obtain ⟨c,C,hc,hC,h⟩ := EuclideanGaussianHeat.subgaussian 1
  refine ⟨c,2*C,hc,by positivity,?_⟩
  intro t ht x y
  have hd : dist (axis x) (axis y) = dist x y := axisIso.dist_map (x:ℝ) (y:ℝ)
  have he := h t ht (axis x) (axis y)
  rw [hd] at he
  simp only [Nat.cast_one, neg_div] at he
  have hp : p t (axis x) (axis y) = EuclideanGaussianHeat.kernel t (axis x) (axis y) :=
    PositiveTimeHeat.zeroExtend_of_pos _ ht _ _
  rw [← hp] at he
  let a := ((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1))
  have ha : 0 ≤ a := Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg dist_nonneg _) ht.le) _
  have h2 : C ≤ 2*C := by linarith
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · exact ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h2 ha)))
      (mul_nonneg hc.le (Real.rpow_nonneg ht.le _))).trans he.1).trans
      (kernel_bound_by_direct t ht x y).1
  · exact (kernel_bound_by_direct t ht x y).2.trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he.2 (by norm_num : (0:ℝ) ≤ 2))

def lowerConstant : ℝ := exists_bounds.choose

def upperConstant : ℝ := exists_bounds.choose_spec.choose

local notation "c" => lowerConstant
local notation "C" => upperConstant

theorem bounds :
    0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : X,
      c * t ^ (-((1:ℝ)/2)) * Real.exp (-(C*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) ≤ q t x y ∧
      q t x y ≤ C * t ^ (-((1:ℝ)/2)) *
        Real.exp (-(c*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) :=
  exists_bounds.choose_spec.choose_spec

theorem uniform_upper_source : ∀ t > 0, ∀ x y, q t x y ≤ C*t^(-(1/2:ℝ)) :=
  SubGaussianKernelBounds.uniform_upper q (1/2) 2 c C bounds.1.le bounds.2.1.le
    (fun t ht x y ↦ (bounds.2.2 t ht x y).2)

theorem orbit_continuous :
    HeatLaplaceResolvent.OrbitContinuous μ q properties.measurable
      properties.nonneg properties.mass properties.symmetric (1/2) C uniform_upper_source := by
  let : LocallyCompactSpace X := isClosed_Ici.locallyCompactSpace
  obtain ⟨hc,hC,h⟩ := bounds
  exact HeatL2C0.continuous_orbit_of_ahlfors μ q properties.measurable
    properties.mass properties.symmetric properties.chapman ⟨0,le_rfl⟩ 1 2 1 2 c C
    (by norm_num) (by norm_num) hc hC
    (fun x r hr ↦ (ahlfors x r hr).1) (fun x r hr ↦ (ahlfors x r hr).2)
    (fun t ht x y ↦ (h t ht x y).1) (fun t ht x y ↦ (h t ht x y).2)

/-- The semigroup and self-adjoint generator of the literal reflected Gaussian kernel. -/
def semigroup : SourceHeatKernelProperties.SemigroupData μ q :=
  HeatSemigroupDataOfKernel.semigroup μ q properties (1/2) C uniform_upper_source orbit_continuous

end BCCK.ClosedHalfLineHeatKernel
