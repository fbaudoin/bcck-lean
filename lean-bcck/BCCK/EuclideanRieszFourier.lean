module
public import BCCK.EuclideanGaussianMellinPairing
public import BCCK.EuclideanRieszFrequencyMellin
public import BCCK.EuclideanRieszCovariance
public import Mathlib.Analysis.Fourier.Convolution

/-! # The original Euclidean Riesz kernel has its reciprocal heat symbol on all Schwartz tests -/

@[expose] public section
open MeasureTheory Set Filter Real FourierTransform
open scoped ENNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanRieszFourier

open EuclideanGaussianHeat EuclideanGaussianSource
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "τ" => (volume.restrict (Ioi (0:ℝ)))
local notation "p" => sourceKernel n
local notation "W" => frequencyWeight n
local notation "Gs" => EuclideanGaussianMellinPairing.mixed n
local notation "Gf" => EuclideanRieszFrequencyMellin.mixed n
local notation "w" => EuclideanRieszFrequencyMellin.weight n

private theorem weighted_row_integrable (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2)
    (x : Xₙ) (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t^(γ-1)*p t 0 x) (Ioi 0) := by
  let A := (Real.sqrt (4*Real.pi))⁻¹^n
  have hd : 0 < dist 0 x := dist_pos.mpr (ne_comm.mp hx)
  have hi := RieszScalarIntegral.integrable_subGaussian n 2 γ (1/4) (dist (0:Xₙ) x)
    (by norm_num) hγ hsub (by norm_num) hd
  apply (hi.const_mul A).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  simp only [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht, power_formula t ht,
    show (1:ℝ)/(2-1)=1 by norm_num,Real.rpow_one, Real.rpow_two,neg_div]
  dsimp [A]
  ring_nf

private theorem spatial_mixed_integral (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2)
    (g : Xₙ → ℂ) (x : Xₙ) (hx : x ≠ 0) :
    (∫ t : ℝ, Gs γ g (t,x) ∂τ) =
      ((Real.Gamma γ * (RieszKernel.kernel γ p 0 x).toReal : ℝ) : ℂ) * g x := by
  have hi := weighted_row_integrable n γ hγ hsub x hx
  have hn := fun t ht ↦ (properties n).nonneg t ht 0 x
  have hI : 0 ≤ ∫ t : ℝ, t^(γ-1)*p t 0 x ∂τ := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (hn t ht)
  have hG : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  change (∫ t : ℝ, ((t^(γ-1)*p t 0 x : ℝ) : ℂ)*g x ∂τ) = _
  rw [integral_mul_const,integral_complex_ofReal, RieszKernel.eq_of_integrable γ hγ p 0 x hi hn,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hG.le) hI)]
  rw [← mul_assoc,mul_inv_cancel₀ hG.ne',one_mul]

private theorem spatial_to_frequency (γ : ℝ) (g : 𝓢(Xₙ,ℂ)) (t : ℝ) (ht : 0 < t) :
    (∫ x : Xₙ, Gs γ ((𝓕 g : 𝓢(Xₙ,ℂ)) : Xₙ → ℂ) (t,x) ∂νₙ) =
      ∫ x : Xₙ, Gf γ g (x,t) ∂νₙ := by
  let f := fun x : Xₙ ↦ (kernel t 0 x : ℂ)
  have hf : Integrable f νₙ := (integrable_row t (0:Xₙ)).ofReal
  have hpair : (∫ x : Xₙ, (𝓕 (g : Xₙ → ℂ)) x * f x ∂νₙ) =
      ∫ x : Xₙ, g x * (𝓕 f) x ∂νₙ := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ Xₙ)
      continuous_fourierChar continuous_inner g.integrable hf
  have hpair' : (∫ x : Xₙ, f x * (𝓕 g) x ∂νₙ) =
      ∫ x : Xₙ, heatMultiplier t x * g x ∂νₙ := by
    simp_rw [mul_comm (f _),SchwartzMap.fourier_coe, ← mul_comm (g _),
      show ∀ x, (𝓕 f) x = heatMultiplier t x from fourier_origin t ht] at hpair ⊢
    exact hpair
  unfold EuclideanGaussianMellinPairing.mixed EuclideanRieszFrequencyMellin.mixed
  simp_rw [Complex.ofReal_mul,mul_assoc,sourceKernel,PositiveTimeHeat.zeroExtend_of_pos _ ht]
  rw [integral_const_mul,integral_const_mul]
  have he (x : Xₙ) : (Real.exp (-(W x*t)) : ℂ) = heatMultiplier t x := by
    unfold frequencyWeight heatMultiplier
    congr 2
    ring
  simp_rw [he]
  congr 1

/-- The original Gamma-normalized Riesz kernel, as a distribution tested against
Fourier transforms of Schwartz functions, has exactly the reciprocal spectral symbol. -/
theorem pairing (hn : 0 < n) (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) (g : 𝓢(Xₙ,ℂ)) :
    (∫ x : Xₙ, ((RieszKernel.kernel γ p 0 x).toReal : ℂ) * (𝓕 g) x ∂νₙ) =
      ∫ ξ : Xₙ, (w γ ξ : ℂ) * g ξ ∂νₙ := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nontrivial Xₙ := inferInstance
  let a := (Real.Gamma γ : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hγ).ne'
  have hs := EuclideanGaussianMellinPairing.integrable_mixed n γ hγ hsub ((𝓕 g : 𝓢(Xₙ,ℂ)) : Xₙ → ℂ)
    (𝓕 g).continuous.measurable (𝓕 g).integrable ((𝓕 g).seminorm ℝ 0 0)
    (SchwartzMap.norm_le_seminorm ℝ (𝓕 g))
  have hf := EuclideanRieszFrequencyMellin.integrable_mixed n hn γ hγ hsub g
    g.continuous.measurable g.integrable (g.seminorm ℝ 0 0) (SchwartzMap.norm_le_seminorm ℝ g)
  calc
    _ = a⁻¹ * ∫ x : Xₙ, ∫ t : ℝ, Gs γ ((𝓕 g : 𝓢(Xₙ,ℂ)) : Xₙ → ℂ) (t,x) ∂τ ∂νₙ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(νₙ).ae_ne 0] with x hx
      rw [spatial_mixed_integral n γ hγ hsub ((𝓕 g : 𝓢(Xₙ,ℂ)) : Xₙ → ℂ) x hx,Complex.ofReal_mul,
        ← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
    _ = a⁻¹ * (∫ t : ℝ, ∫ x : Xₙ, Gs γ ((𝓕 g : 𝓢(Xₙ,ℂ)) : Xₙ → ℂ) (t,x) ∂νₙ ∂τ) := by
      rw [← integral_prod_symm _ hs, integral_prod _ hs]
    _ = a⁻¹ * ∫ t : ℝ, ∫ x : Xₙ, Gf γ g (x,t) ∂νₙ ∂τ := by
      congr 1
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono (spatial_to_frequency n γ g))
    _ = a⁻¹ * ∫ x : Xₙ, ∫ t : ℝ, Gf γ g (x,t) ∂τ ∂νₙ := by
      rw [← integral_prod_symm _ hf, integral_prod _ hf]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(νₙ).ae_ne 0] with x hx
      rw [EuclideanRieszFrequencyMellin.integral_mixed n γ hγ g x hx,Complex.ofReal_mul,
        ← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha,one_mul]

end BCCK.EuclideanRieszFourier
