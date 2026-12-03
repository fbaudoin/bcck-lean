module
public import BCCK.EuclideanGaussianFourierEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # The frequency Mellin integral and its reciprocal Gaussian symbol -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanRieszFrequencyMellin

open EuclideanGaussianHeat
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "τ" => (volume.restrict (Ioi (0:ℝ)))
local notation "W" => frequencyWeight n

/-- The exact inverse-power weight for the original Euclidean Gaussian symbol. -/
def weight (γ : ℝ) (x : Xₙ) : ℝ := (W x)^(-γ)

theorem weight_eq (γ : ℝ) (x : Xₙ) :
    weight n γ x = (4*Real.pi^2)^(-γ) * ‖x‖^(-(2*γ)) := by
  unfold weight frequencyWeight
  rw [Real.mul_rpow (by positivity : 0 ≤ 4*Real.pi^2) (sq_nonneg _),
    ← Real.rpow_natCast ‖x‖ 2,← Real.rpow_mul (norm_nonneg _)]
  congr 2
  ring

/-- The inverse-power weight times a bounded integrable test is spatially integrable. -/
theorem integrable_weighted_norm (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2)
    (g : Xₙ → ℂ) (hg : Measurable g) (hi : Integrable g νₙ) (M : ℝ) (hM : ∀ x, ‖g x‖≤M) :
    Integrable (fun x : Xₙ ↦ weight n γ x * ‖g x‖) νₙ := by
  let A := (4*Real.pi^2)^(-γ)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hm : Measurable (fun x : Xₙ ↦ weight n γ x * ‖g x‖) := by
    unfold weight frequencyWeight
    exact ((measurable_const.mul (continuous_norm.measurable.pow_const (2:ℕ))).pow_const _).mul hg.norm
  have hdim : 1 ≤ Module.finrank ℝ Xₙ := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    exact hn
  have hα : 2*γ < (Module.finrank ℝ Xₙ : ℝ) := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    linarith
  let B := Metric.ball (0:Xₙ) 1
  have hb : IntegrableOn (fun x : Xₙ ↦ weight n γ x * ‖g x‖) B νₙ := by
    apply integrableOn_ball_of_norm_le_rpow hdim hα (C := A*M) _ hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖weight n γ x * ‖g x‖‖ ≤ A*M*‖x‖^(-(2*γ))
    rw [weight_eq,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (A*‖x‖^(-(2*γ)))*M :=
        mul_le_mul_of_nonneg_left (hM x) (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  have hc : IntegrableOn (fun x : Xₙ ↦ weight n γ x * ‖g x‖) Bᶜ νₙ := by
    apply (hi.norm.const_mul A).integrableOn.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with x hx
    have hr : 1 ≤ ‖x‖ := le_of_not_gt (fun h ↦ hx (by
      rw [Metric.mem_ball,dist_zero_right]
      exact h))
    rw [weight_eq,Real.norm_of_nonneg (by positivity)]
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hr (by linarith : -(2*γ) ≤ 0)
    rw [Real.one_rpow] at h
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA) (norm_nonneg (g x))
    simpa only [mul_one] using hm
  have hBC := hb.union hc
  rw [union_compl_self,integrableOn_univ] at hBC
  exact hBC

/-- The literal time-frequency integrand from Fourier transforming the heat row. -/
def mixed (γ : ℝ) (g : Xₙ → ℂ) (z : Xₙ × ℝ) : ℂ :=
  ((z.2^(γ-1) * Real.exp (-(W z.1*z.2)) : ℝ) : ℂ) * g z.1

private theorem integrable_scalar (γ : ℝ) (hγ : 0 < γ) (x : Xₙ) (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t^(γ-1) * Real.exp (-(W x*t))) (Ioi 0) := by
  have hp : 0 < W x := by
    unfold frequencyWeight
    exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  simpa only [Real.rpow_one,neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < γ-1) zero_lt_one hp)

private theorem scalar_eq (γ : ℝ) (hγ : 0 < γ) (x : Xₙ) (hx : x ≠ 0) :
    (∫ t in Ioi (0:ℝ), t^(γ-1) * Real.exp (-(W x*t))) =
      Real.Gamma γ * weight n γ x := by
  have hp : 0 < W x := by
    unfold frequencyWeight
    exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hp,weight,Real.rpow_neg hp.le,one_div,
    Real.inv_rpow hp.le,mul_comm]

/-- The genuine Mellin time integral equals the inverse power off the zero frequency. -/
theorem integral_mixed (γ : ℝ) (hγ : 0 < γ) (g : Xₙ → ℂ) (x : Xₙ) (hx : x ≠ 0) :
    (∫ t : ℝ, mixed n γ g (x,t) ∂τ) = ((Real.Gamma γ * weight n γ x : ℝ) : ℂ) * g x := by
  change (∫ t : ℝ, ((t^(γ-1)*Real.exp (-(W x*t)) : ℝ) : ℂ) * g x ∂τ) = _
  rw [integral_mul_const,integral_complex_ofReal,scalar_eq n γ hγ x hx]

/-- Absolute joint integrability on the exact frequency and positive-time product. -/
theorem integrable_mixed (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2)
    (g : Xₙ → ℂ) (hg : Measurable g) (hi : Integrable g νₙ) (M : ℝ) (hM : ∀ x, ‖g x‖≤M) :
    Integrable (mixed n γ g) ((νₙ).prod τ) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial Xₙ := inferInstance
  have hm : Measurable (mixed n γ g) := by
    unfold mixed frequencyWeight
    fun_prop
  have hweighted := (integrable_weighted_norm n hn γ hγ hsub g hg hi M hM).const_mul (Real.Gamma γ)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨((νₙ).ae_ne 0).mono (fun x hx ↦ ?_),hweighted.congr ?_⟩
  · have he : Integrable (fun t : ℝ ↦ ((t^(γ-1)*Real.exp (-(W x*t)) : ℝ) : ℂ)) τ :=
      (integrable_scalar n γ hγ x hx).ofReal
    exact he.mul_const (g x)
  · filter_upwards [(νₙ).ae_ne 0] with x hx
    have hnorm : (∫ t : ℝ, ‖mixed n γ g (x,t)‖ ∂τ) =
        (Real.Gamma γ*weight n γ x)*‖g x‖ := by
      calc
        _ = ∫ t : ℝ, (t^(γ-1)*Real.exp (-(W x*t)))*‖g x‖ ∂τ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          change 0 < t at ht
          change ‖((t^(γ-1)*Real.exp (-(W x*t)) : ℝ) : ℂ)*g x‖ = _
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        _ = _ := by rw [integral_mul_const,scalar_eq n γ hγ x hx]
    rw [hnorm]
    ring

end BCCK.EuclideanRieszFrequencyMellin
