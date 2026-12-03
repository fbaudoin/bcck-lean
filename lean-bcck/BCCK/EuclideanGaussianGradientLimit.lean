module
public import BCCK.EuclideanCompactLipschitzEnergy
public import BCCK.EuclideanDirectionalEnergyLimit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # The directional limit of actual Gaussian heat is the Euclidean gradient energy -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2500000

namespace BCCK.EuclideanGaussianGradientLimit

open EuclideanGaussianHeat EuclideanDirectionalEnergyLimit EuclideanCompactLipschitzEnergy
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "γₙ" => stdGaussian (Space n)

private theorem integral_sq_linear (D : Xₙ →L[ℝ] ℝ) :
    (∫ z : Xₙ, (D z)^2 ∂γₙ) = ‖D‖^2 := by
  have h := variance_dual_stdGaussian D
  rw [variance_eq_integral D.continuous.aemeasurable,
    integral_strongDual_stdGaussian D] at h
  simpa only [sub_zero] using h

private theorem integrate_directional (g : Xₙ → ℝ) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) :
    (∫ z : Xₙ, ∫ x : Xₙ, (fderiv ℝ g x z)^2 ∂νₙ ∂γₙ) =
      ∫ x : Xₙ, ‖fderiv ℝ g x‖^2 ∂νₙ := by
  let D (q : Xₙ × Xₙ) := (fderiv ℝ g q.1 q.2)^2
  have hm : Continuous D := (hg.continuous_fderiv_apply one_ne_zero).pow 2
  have hx : Integrable (fun x : Xₙ ↦ ‖fderiv ℝ g x‖^2) νₙ := by
    apply ((hg.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    apply (hs.fderiv ℝ).mono
    intro x hx
    contrapose hx
    simp only [Function.notMem_support] at hx ⊢
    change ‖fderiv ℝ g x‖^2 = 0
    rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have hy (x : Xₙ) : Integrable (fun z : Xₙ ↦ D (x,z)) γₙ := by
    apply ((integrable_gaussian_norm_sq n).const_mul (‖fderiv ℝ g x‖^2)).mono'
      (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    change ‖(fderiv ℝ g x z)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity :
      0 ≤ ‖fderiv ℝ g x‖*‖z‖)).mpr ((fderiv ℝ g x).le_opNorm z)
    simpa only [D,Real.norm_eq_abs,sq_abs] using hb
  have hD : Integrable D ((νₙ).prod γₙ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hy, hx.congr ?_⟩
    apply Eventually.of_forall
    intro x
    simp_rw [show ∀ z : Xₙ, ‖D (x,z)‖ = D (x,z) from
      fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
    exact (integral_sq_linear n (fderiv ℝ g x)).symm
  rw [← integral_prod_symm _ hD,integral_prod _ hD]
  exact integral_congr_ae (Eventually.of_forall (fun x ↦ integral_sq_linear n (fderiv ℝ g x)))

/-- The joint Gaussian displacement quotient converges to the usual gradient energy. -/
theorem tendsto_integral_quotient (g : Xₙ → ℝ) (hg : ContDiff ℝ 1 g)
    (hs : HasCompactSupport g) (L : ℝ≥0) (hL : LipschitzWith L g) :
    Tendsto (fun a : ℝ ↦ ∫ z : Xₙ, ∫ x : Xₙ, (quotient g a z x)^2 ∂νₙ ∂γₙ)
      (𝓝[≠] 0) (𝓝 (∫ x : Xₙ, ‖fderiv ℝ g x‖^2 ∂νₙ)) := by
  let K := tsupport g
  let B := 2 * (νₙ).real K * (L:ℝ)^2
  have hK : IsCompact K := hs
  have hzero : ∀ x ∉ K, g x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  rw [← integrate_directional n g hg hs]
  apply tendsto_integral_filter_of_dominated_convergence (fun z : Xₙ ↦ B * ‖z‖^2)
  · apply Eventually.of_forall
    intro a
    have hT : Continuous (fun q : Xₙ × Xₙ ↦ q.2 + a • q.1) := by fun_prop
    have hm : Continuous (fun q : Xₙ × Xₙ ↦ (quotient g a q.1 q.2)^2) :=
      (((hL.continuous.comp hT).sub (hL.continuous.comp continuous_snd)).div_const a).pow 2
    exact hm.aestronglyMeasurable.integral_prod_right'
  · apply eventually_nhdsWithin_of_forall
    intro a ha
    have ha₀ : a ≠ 0 := ha
    apply Eventually.of_forall
    intro z
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _))]
    simp_rw [quotient, div_pow]
    rw [integral_div, div_le_iff₀ (sq_pos_of_ne_zero ha₀)]
    convert (integrable_translation n g L hL K hK hzero a).2 z using 1
    dsimp [B]
    ring
  · exact (integrable_gaussian_norm_sq n).const_mul B
  · exact Eventually.of_forall (tendsto_integral_sq g (hg.differentiable one_ne_zero) L hL K hK hzero)

end BCCK.EuclideanGaussianGradientLimit
