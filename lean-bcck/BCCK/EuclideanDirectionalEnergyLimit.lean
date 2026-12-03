module
public import BCCK.CompactLipschitzTranslation
public import BCCK.EuclideanGaussianHeat
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Directional translation energies converge on compact differentiable Euclidean tests -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal Pointwise
noncomputable section

namespace BCCK.EuclideanDirectionalEnergyLimit

open EuclideanGaussianHeat
variable {n : ℕ}
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))

/-- Translation difference divided by the scalar displacement. -/
def quotient (g : Xₙ → ℝ) (a : ℝ) (z x : Xₙ) : ℝ :=
  (g (x+a • z)-g x)/a

private theorem quotient_bound (g : Xₙ → ℝ) (L : ℝ≥0) (hL : LipschitzWith L g)
    (a : ℝ) (z x : Xₙ) : ‖quotient g a z x‖ ≤ (L:ℝ)*‖z‖ := by
  by_cases ha : a = 0
  · simp only [ha, quotient, div_zero, norm_zero]
    positivity
  rw [quotient, norm_div, div_le_iff₀ (norm_pos_iff.mpr ha)]
  have h := hL.dist_le_mul (x+a • z) x
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- Zero-displacement limit of the directional quotient at an individual point. -/
theorem tendsto_quotient (g : Xₙ → ℝ) (hd : Differentiable ℝ g) (z x : Xₙ) :
    Tendsto (fun a : ℝ ↦ quotient g a z x) (𝓝[≠] 0) (𝓝 (fderiv ℝ g x z)) := by
  have hline : HasDerivAt (fun a : ℝ ↦ x+a • z) z 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const z |>.const_add x
  have hf : HasFDerivAt g (fderiv ℝ g x) (x+(0:ℝ) • z) := by
    simpa only [zero_smul,add_zero] using (hd x).hasFDerivAt
  have h := hf.comp_hasDerivAt 0 hline
  have hs := h.tendsto_slope_zero
  simpa only [zero_smul,add_zero,zero_add,Function.comp_apply,div_eq_inv_mul,smul_eq_mul,quotient] using hs

/-- Integrating a squared directional quotient gives the squared directional derivative at zero. -/
theorem tendsto_integral_sq (g : Xₙ → ℝ) (hd : Differentiable ℝ g)
    (L : ℝ≥0) (hL : LipschitzWith L g) (K : Set Xₙ) (hK : IsCompact K)
    (hs : ∀ x ∉ K, g x = 0) (z : Xₙ) :
    Tendsto (fun a : ℝ ↦ ∫ x, (quotient g a z x)^2 ∂νₙ) (𝓝[≠] 0)
      (𝓝 (∫ x, (fderiv ℝ g x z)^2 ∂νₙ)) := by
  let B := K ∪ (K + Metric.closedBall (0 : Xₙ) ‖z‖)
  have hB : IsCompact B := hK.union (hK.add (isCompact_closedBall _ _))
  let M : ℝ := ((L:ℝ)*‖z‖)^2
  apply tendsto_integral_filter_of_dominated_convergence (B.indicator (fun _ ↦ M))
  · apply Eventually.of_forall
    intro a
    apply Continuous.aestronglyMeasurable
    have hT : Continuous (fun x : Xₙ ↦ x+a • z) := continuous_id.add continuous_const
    exact (((hL.continuous.comp hT).sub hL.continuous).div_const a).pow 2
  · have h₁ : ∀ᶠ a : ℝ in 𝓝 0, ‖a‖ < 1 :=
      continuous_norm.continuousAt.eventually (eventually_lt_nhds (show ‖(0:ℝ)‖ < 1 by simp))
    apply (eventually_nhdsWithin_of_eventually_nhds h₁).mono
    intro a ha
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      change (quotient g a z x)^2 ≤ ((L:ℝ)*‖z‖)^2
      have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity :
        0 ≤ (L:ℝ)*‖z‖)).mpr (quotient_bound g L hL a z x)
      simpa only [Real.norm_eq_abs, sq_abs] using hb
    · rw [indicator_of_notMem hx]
      have hxK : x ∉ K := fun h ↦ hx (Or.inl h)
      have hxK' : x+a • z ∉ K := by
        intro h
        apply hx
        right
        refine ⟨x+a • z,h,-(a • z),?_,by simp⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg z) ha.le
      simp only [quotient,hs x hxK,hs _ hxK',sub_self,zero_div,zero_pow (by decide : 2 ≠ 0),le_refl]
  · exact (integrableOn_const (hB.measure_lt_top.ne)).integrable_indicator hB.measurableSet
  · exact Eventually.of_forall (fun x ↦ (tendsto_quotient g hd z x).pow 2)

end BCCK.EuclideanDirectionalEnergyLimit
