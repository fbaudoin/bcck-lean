module
public import BCCK.EuclideanGaussianSource
public import BCCK.RieszConvolution
public import BCCK.RieszDiagonal

/-! # The actual Euclidean Riesz covariance is the exact fractional power of distance -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanRieszCovariance

open EuclideanGaussianHeat EuclideanGaussianSource
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "N" => (Real.sqrt (4*Real.pi))⁻¹ ^ n

/-- The literal source Riesz kernel on distinct Euclidean points has exact power
(2\gamma-n), with one positive prefactor independent of the two points. -/
theorem riesz_power (γ : ℝ) (hγ : 0 < γ) (hsub : γ < (n:ℝ)/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : Xₙ, x ≠ y →
      RieszKernel.kernel γ p x y = ENNReal.ofReal (c * dist x y ^ (2*γ-n)) := by
  obtain ⟨A,hA,h⟩ := RieszScalarIntegral.subGaussian_integral n 2 γ (1/4)
    (by norm_num) hγ hsub (by norm_num)
  have hN : 0 < N := by positivity
  refine ⟨N*A,mul_pos hN hA,fun x y hxy ↦ ?_⟩
  have hd : 0 < dist x y := dist_pos.mpr hxy
  let w := fun t : ℝ ↦ t ^ (γ-1) * (t ^ (-(n:ℝ)/2) *
    Real.exp (-((1/4:ℝ) * (dist x y ^ (2:ℝ) / t)^(1/((2:ℝ)-1)))))
  have hw : IntegrableOn w (Ioi 0) :=
    RieszScalarIntegral.integrable_subGaussian n 2 γ (1/4) (dist x y)
      (by norm_num) hγ hsub (by norm_num) hd
  have he (t : ℝ) (ht : 0 < t) : t^(γ-1) * p t x y = N * w t := by
    rw [sourceKernel,PositiveTimeHeat.zeroExtend_of_pos _ ht,power_formula t ht]
    simp only [w,Real.rpow_two, show (1:ℝ)/(2-1)=1 by norm_num,Real.rpow_one]
    ring_nf
  have hi : IntegrableOn (fun t : ℝ ↦ t^(γ-1) * p t x y) (Ioi 0) :=
    (hw.const_mul N).congr
      ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht ↦ (he t ht).symm))
  rw [RieszKernel.eq_of_integrable γ hγ p x y hi (fun t ht ↦ (properties n).nonneg t ht x y)]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul]
  have hh : (Real.Gamma γ)⁻¹ * (∫ t in Ioi (0 : ℝ), w t) = A * dist x y ^ (γ*2-n) :=
    h (dist x y) hd
  congr 1
  calc
    _ = N * ((Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ), w t) := by ring
    _ = _ := by rw [hh, mul_comm γ 2]; ring_nf

/-- The colored covariance from the actual factor rows has exact Riesz exponent
(4\alpha-n) off the diagonal, and the diagonal remains infinite. -/
theorem colored_covariance (α : ℝ) (hα : 0 < α) (hsub : 2*α < (n:ℝ)/2) :
    ∃ c : ℝ, 0 < c ∧
      (∀ x y : Xₙ, x ≠ y →
       AdmissibleTests.covariance νₙ (RieszKernel.kernel α p) x y =
         ENNReal.ofReal (c * dist x y ^ (4*α-n))) ∧
      ∀ x : Xₙ, AdmissibleTests.covariance νₙ (RieszKernel.kernel α p) x x = ⊤ := by
  obtain ⟨c,hc,h⟩ := riesz_power n (2*α) (by positivity) hsub
  have hfac := RieszConvolution.factor_covariance νₙ α hα p (properties n).measurable
      (properties n).nonneg (properties n).symmetric (properties n).chapman
  refine ⟨c,hc,fun x y hxy ↦ ?_,fun x ↦ ?_⟩
  · rw [hfac, h x y hxy, show 2*(2*α) - n = 4*α - n by ring]
  · rw [hfac]
    apply RieszDiagonal.kernel_eq_top p (2*α) ((n:ℝ)/2) N (by positivity) (by positivity) x
    intro t ht
    rw [sourceKernel,PositiveTimeHeat.zeroExtend_of_pos _ ht,power_formula t ht,dist_self]
    simp [neg_div]

end BCCK.EuclideanRieszCovariance
