module
public import BCCK.EuclideanGaussianHunt
public import BCCK.HeatDifferenceEnergy

/-! # The Euclidean energy at a positive lag is the Gaussian difference quotient -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianDifferenceEnergy

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "F" => Lp ℝ (2:ℝ≥0∞) νₙ
local notation "s" => semigroup n

/-- The literal heat-form loss equals the expected translated difference
square divided by twice the lag, on the original (L²) space. -/
theorem finite_energy (t : ℝ≥0) (ht : 0 < t) (f : F) :
    SemigroupEnergyEstimates.finiteEnergy (s).operator t f =
      (∫ x, ∫ z, (f x - f (x + Real.sqrt (2*(t:ℝ)) • z))^2
        ∂stdGaussian Xₙ ∂νₙ) / (2*(t:ℝ)) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  let k := properties n
  let hm := k.measurable.comp (measurable_const.prodMk measurable_id :
    Measurable (fun a : Xₙ × Xₙ ↦ ((t:ℝ),a)))
  let P := HeatL2Operator.operator νₙ (p t) hm (k.nonneg t ht') (k.mass t ht')
    (upperConstant n * (t:ℝ)^(-((n:ℝ)/2))) (uniform_upper n t ht') (k.symmetric t)
  have hP : P f = (s).operator t f := by
    apply Lp.ext
    exact (HeatL2Operator.operator_ae νₙ (p t) hm (k.nonneg t ht') (k.mass t ht')
      (upperConstant n * (t:ℝ)^(-((n:ℝ)/2))) (uniform_upper n t ht') (k.symmetric t) f).trans
        ((s).kernel t ht f).symm
  obtain ⟨hi,he⟩ := HeatDifferenceEnergy.difference_eq νₙ (p t) hm
    (k.nonneg t ht') (k.mass t ht') (k.symmetric t)
    (upperConstant n * (t:ℝ)^(-((n:ℝ)/2))) (uniform_upper n t ht') f
  change _ = 2 * (‖f‖^2 - inner ℝ f (P f)) at he
  rw [hP, integral_prod _ hi] at he
  have hTrans (x : Xₙ) : (∫ y, p t x y * (f x - f y)^2 ∂νₙ) =
      ∫ z, (f x - f (x + Real.sqrt (2*(t:ℝ)) • z))^2 ∂stdGaussian Xₙ := by
    have hmeas : Measurable (fun y : Xₙ ↦ (f x-f y)^2) :=
      (measurable_const.sub (Lp.stronglyMeasurable f).measurable).pow_const 2
    rw [← HeatTransitionContinuity.integral_row νₙ p k t ht x (fun y ↦ (f x-f y)^2)]
    change (∫ y, (f x-f y)^2 ∂EuclideanGaussianPath.transition n t x) = _
    rw [EuclideanGaussianPath.transition_pos n t ht x, transition_eq_stdGaussian_map t ht' x,
      integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  simp_rw [hTrans] at he
  rw [SemigroupEnergyEstimates.finiteEnergy, SourceSemigroupKernelSymmetry.extend,
    Real.toNNReal_coe, real_inner_self_eq_norm_sq, he]
  ring

end BCCK.EuclideanGaussianDifferenceEnergy
