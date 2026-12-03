module
public import BCCK.EuclideanRieszFourier
public import BCCK.EuclideanRieszSpectralCondition

/-! # The actual Euclidean covariance measure has the Riesz spectral measure -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanRieszSpectralMeasure

open EuclideanGaussianHeat EuclideanGaussianSource
open EuclideanRieszFrequencyMellin
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "G" => RieszKernel.kernel

/-- The original spatial covariance kernel based at the origin, as a measure. -/
def covariance (γ : ℝ) : Measure Xₙ := (νₙ).withDensity (G γ p 0)

/-- The reciprocal heat multiplier, as an actual Euclidean spectral measure. -/
def spectral (γ : ℝ) : Measure Xₙ := (νₙ).withDensity (fun x ↦ ENNReal.ofReal (weight n γ x))

private theorem covariance_measurable (γ : ℝ) : Measurable (G γ p 0) := by
  let F := fun q : Xₙ × ℝ ↦ ENNReal.ofReal (q.2^(γ-1) * p q.2 0 q.1)
  have hF : Measurable F :=
    ((measurable_snd.pow_const (γ-1)).mul ((properties n).measurable.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))).ennreal_ofReal
  change Measurable (fun x : Xₙ ↦ ENNReal.ofReal ((Real.Gamma γ)⁻¹) *
    ∫⁻ t in Ioi (0:ℝ), F (x,t))
  exact measurable_const.mul (hF.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))))

private theorem spectral_measurable (γ : ℝ) :
    Measurable (fun x : Xₙ ↦ ENNReal.ofReal (weight n γ x)) := by
  unfold weight frequencyWeight
  fun_prop

private theorem covariance_ae_finite (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) :
    ∀ᵐ x ∂νₙ, G γ p 0 x < ∞ := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial Xₙ := inferInstance
  obtain ⟨c,_,h⟩ := EuclideanRieszCovariance.riesz_power n γ hγ hsub
  filter_upwards [(νₙ).ae_ne 0] with x hx
  rw [h 0 x (ne_comm.mp hx)]
  exact ENNReal.ofReal_lt_top

private theorem weight_ofReal_toReal (γ : ℝ) (x : Xₙ) :
    (ENNReal.ofReal (weight n γ x)).toReal = weight n γ x :=
  ENNReal.toReal_ofReal (Real.rpow_nonneg (frequencyWeight_nonneg n x) _)

private theorem integrable_decay (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) :
    Integrable (fun x : Xₙ ↦ weight n γ x * (1+‖x‖)^(-((νₙ).integrablePower:ℝ))) νₙ := by
  let f := fun x : Xₙ ↦ (1+‖x‖)^(-((νₙ).integrablePower:ℝ))
  have hf : Integrable f νₙ := (νₙ).integrable_pow_neg_integrablePower
  have hfm : Measurable f := by unfold f; fun_prop
  have hnonneg (x : Xₙ) : 0 ≤ f x := by unfold f; positivity
  have hB (x : Xₙ) : ‖(f x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (hnonneg x)]
    have hh := Real.rpow_le_rpow_of_nonpos zero_lt_one
      (show 1 ≤ 1+‖x‖ by linarith [norm_nonneg x])
      (neg_nonpos.mpr (Nat.cast_nonneg ((νₙ).integrablePower)) : -((νₙ).integrablePower:ℝ) ≤ 0)
    simpa only [f,Real.one_rpow] using hh
  have h := integrable_weighted_norm n hn γ hγ hsub (fun x ↦ (f x : ℂ))
    (Complex.continuous_ofReal.measurable.comp hfm) hf.ofReal 1 hB
  apply h.congr
  exact Eventually.of_forall (fun x ↦ by
    change weight n γ x * ‖(f x : ℂ)‖ = weight n γ x * f x
    rw [Complex.norm_real,Real.norm_of_nonneg (hnonneg x)])

theorem spectral_temperate (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) :
    (spectral n γ).HasTemperateGrowth := by
  refine ⟨⟨(νₙ).integrablePower,?_⟩⟩
  unfold spectral
  rw [integrable_withDensity_iff_integrable_smul' (spectral_measurable n γ)
    (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simpa only [weight_ofReal_toReal,smul_eq_mul] using integrable_decay n hn γ hγ hsub

theorem covariance_temperate (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) :
    (covariance n γ).HasTemperateGrowth := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial Xₙ := inferInstance
  let η := (n:ℝ)/2-γ
  obtain ⟨c,hc,h⟩ := EuclideanRieszCovariance.riesz_power n γ hγ hsub
  let A := (4*Real.pi^2)^(-η)
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨⟨(νₙ).integrablePower,?_⟩⟩
  unfold covariance
  rw [integrable_withDensity_iff_integrable_smul' (covariance_measurable n γ)
    (covariance_ae_finite n hn γ hγ hsub)]
  have hI := (integrable_decay n hn η (sub_pos.mpr hsub) (sub_lt_self _ hγ)).const_mul (c/A)
  apply hI.congr
  filter_upwards [(νₙ).ae_ne 0] with x hx
  have he : (G γ p 0 x).toReal = c * ‖x‖^(2*γ-n) := by
    rw [h 0 x (ne_comm.mp hx),ENNReal.toReal_ofReal (by positivity),dist_zero_left]
  change (c/A) * (weight n η x*(1+‖x‖)^(-((νₙ).integrablePower:ℝ))) =
    (G γ p 0 x).toReal * (1+‖x‖)^(-((νₙ).integrablePower:ℝ))
  rw [he,weight_eq,show -(2*η) = 2*γ-n by dsimp [η]; ring]
  change (c/A)*(A*‖x‖^(2*γ-n)*(1+‖x‖)^(-((νₙ).integrablePower:ℝ))) = _
  calc
    _ = (c/A*A)*(‖x‖^(2*γ-n)*(1+‖x‖)^(-((νₙ).integrablePower:ℝ))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hA.ne']; ring

/-- Fourier transformation of the actual covariance measure gives the actual
positive Riesz spectral measure, with the literal reciprocal symbol. -/
theorem fourier_covariance (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) :
    letI : (covariance n γ).HasTemperateGrowth := covariance_temperate n hn γ hγ hsub
    letI : (spectral n γ).HasTemperateGrowth := spectral_temperate n hn γ hγ hsub
    𝓕 ((covariance n γ).toTemperedDistribution) = (spectral n γ).toTemperedDistribution := by
  let : (covariance n γ).HasTemperateGrowth := covariance_temperate n hn γ hγ hsub
  let : (spectral n γ).HasTemperateGrowth := spectral_temperate n hn γ hγ hsub
  ext g
  rw [TemperedDistribution.fourier_apply]
  change (∫ x : Xₙ, (𝓕 g) x ∂covariance n γ) = ∫ x : Xₙ, g x ∂spectral n γ
  unfold covariance spectral
  rw [integral_withDensity_eq_integral_toReal_smul (covariance_measurable n γ)
      (covariance_ae_finite n hn γ hγ hsub),
    integral_withDensity_eq_integral_toReal_smul (spectral_measurable n γ)
      (Eventually.of_forall (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [weight_ofReal_toReal,Complex.real_smul]
  exact EuclideanRieszFourier.pairing n hn γ hγ hsub g

end BCCK.EuclideanRieszSpectralMeasure
