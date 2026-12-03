module
public import BCCK.EuclideanGaussianClosedForm
public import BCCK.EuclideanGaussianGradientLimit

/-! # The actual Gaussian form equals the gradient energy on compact differentiable tests -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianGradientForm

open EuclideanGaussianHeat EuclideanGaussianClosedForm EuclideanGaussianSemigroup
open EuclideanDirectionalEnergyLimit EuclideanGaussianGradientLimit

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "γₙ" => stdGaussian (Space n)
local notation "p" => EuclideanGaussianSource.sourceKernel n
local notation "ρ" => (n : ℝ)/2

/-- The diagonal of the original closed heat form is exactly the usual integral
of the squared gradient for every compactly supported C¹ representative. -/
theorem energy_eq_gradient (u : SpaceOfForm n) (g : Xₙ → ℝ)
    (hu : (inclusion n u : Xₙ → ℝ) =ᵐ[νₙ] g) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) :
    energy n u u = ∫ x : Xₙ, ‖fderiv ℝ g x‖^2 ∂νₙ := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hg one_ne_zero
  let a : ℝ → ℝ := fun t ↦ Real.sqrt (2*t)
  have ha : Tendsto a (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous a := Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      have ht : Tendsto a (𝓝 0) (𝓝 (a 0)) := hc.continuousAt
      rw [show a 0 = 0 by simp [a]] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · apply eventually_nhdsWithin_of_forall
      intro t ht
      exact (Real.sqrt_pos_of_pos (mul_pos zero_lt_two ht)).ne'
  have h := (tendsto_integral_quotient n g hg hs L hL).comp ha
  have he : Tendsto (fun t : ℝ ↦ SemigroupEnergyEstimates.finiteEnergy (semigroup n).operator t
      (inclusion n u)) (𝓝[>] 0) (𝓝 (∫ x : Xₙ, ‖fderiv ℝ g x‖^2 ∂νₙ)) := by
    apply h.congr'
    apply eventually_nhdsWithin_of_forall
    intro t ht
    have hp : 0 < t := ht
    have he := EuclideanCompactLipschitzEnergy.finiteEnergy_eq n (inclusion n u) g hu L hL
      (tsupport g) hs (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
      t.toNNReal (Real.toNNReal_pos.mpr hp)
    rw [Real.coe_toNNReal _ hp.le] at he
    change (∫ z : Xₙ, ∫ x : Xₙ, (quotient g (a t) z x)^2 ∂νₙ ∂γₙ) =
      SemigroupEnergyEstimates.finiteEnergy (semigroup n).operator t (inclusion n u)
    rw [he]
    simp_rw [quotient,div_pow,integral_div]
    rw [show (a t)^2 = 2*t from Real.sq_sqrt (by positivity)]
  exact tendsto_nhds_unique (OriginalHeatEnergy.tendsto_finiteEnergy νₙ p
    (continuousOn_sourceKernel n) (EuclideanGaussianSource.properties n).nonneg
    (EuclideanGaussianSource.properties n).mass
    (fun t _ x y ↦ (EuclideanGaussianSource.properties n).symmetric t x y)
    ρ (upperConstant n) (uniform_upper n) (semigroup n) u) he

end BCCK.EuclideanGaussianGradientForm
