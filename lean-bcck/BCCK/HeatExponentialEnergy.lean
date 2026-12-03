module

public import BCCK.TimeWeightedHeatEnergy
public import PAM.VolterraPowerKernel

/-! # Genuine finite exponential majorants for singular heat time integrals -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.HeatExponentialEnergy

/-- The actual nonnegative time integral has the exact Gamma/Laplace majorant. -/
theorem integral_le (a ρ A B T : ℝ) (ha : -1 < a) (hρ : 0 < ρ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 < T) :
    (∫⁻ s in Ioo (0 : ℝ) T, ENNReal.ofReal (B * Real.exp (ρ * s)) *
      ENNReal.ofReal (A * (T - s) ^ a)) ≤
      ENNReal.ofReal (B * A * Real.exp (ρ * T) *
        ((1 / ρ) ^ (a + 1) * Real.Gamma (a + 1))) := by
  let k := PAM.VolterraPowerKernel.kernel a
  have hi := PAM.VolterraLaplace.integrable_exp_convolution k ρ T hT.le
    (PAM.VolterraPowerKernel.integrableOn_kernel a T ha hT.le)
  have hpos : ∀ s ∈ Ioo (0 : ℝ) T,
      B * A * (k (T - s) * Real.exp (ρ * s)) =
        B * Real.exp (ρ * s) * (A * (T - s) ^ a) := by
    intro s hs
    simp only [k, PAM.VolterraPowerKernel.kernel, indicator_of_mem (show T - s ∈ Ioi (0 : ℝ) from sub_pos.mpr hs.2)]
    ring
  have hif : IntegrableOn (fun s ↦ B * Real.exp (ρ * s) * (A * (T - s) ^ a)) (Ioo 0 T) :=
    (IntegrableOn.mono_set (hi.const_mul (B * A)) Ioo_subset_Ioc_self).congr_fun hpos measurableSet_Ioo
  calc
    _ = ENNReal.ofReal (∫ s in Ioo (0 : ℝ) T,
        B * Real.exp (ρ * s) * (A * (T - s) ^ a)) := by
      simp_rw [← ENNReal.ofReal_mul (mul_nonneg hB (Real.exp_pos _).le)]
      symm
      apply ofReal_integral_eq_lintegral_ofReal hif
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_nonneg (mul_nonneg hB (Real.exp_pos _).le)
        (mul_nonneg hA (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he : (∫ s in Ioo (0 : ℝ) T,
          B * Real.exp (ρ * s) * (A * (T - s) ^ a)) =
          B * A * PAM.VolterraLaplace.convolution k (fun s ↦ Real.exp (ρ * s)) T := by
        rw [PAM.VolterraLaplace.convolution, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        exact (hpos s hs).symm
      rw [he]
      have hb := mul_le_mul_of_nonneg_left
        (PAM.VolterraLaplace.convolution_exp_le k ρ T hT.le
          (fun r _ ↦ PAM.VolterraPowerKernel.kernel_nonneg a r)
          (PAM.VolterraPowerKernel.integrable_laplace a ρ ha hρ)) (mul_nonneg hB hA)
      rw [PAM.VolterraPowerKernel.laplace_eq a ρ ha hρ] at hb
      simpa only [mul_assoc] using hb

/-- The original fixed covariance heat coefficient. -/
def coefficient (γ r C : ℝ) : ℝ :=
  (C * Real.Gamma (r - 2 * γ) / Real.Gamma r) * 2 ^ (2 * γ - r)

/-- Nonnegativity uses the actual source positive-order domain. -/
theorem coefficient_nonneg (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C) :
    0 ≤ coefficient γ r C :=
  mul_nonneg (div_nonneg (mul_nonneg hC
    (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
    (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le)
    (Real.rpow_nonneg (by norm_num) _)

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  (P : Measure Ω) [SFinite P] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

include hp hn hmass hsym hCK hu in
/-- Original random heat integrands have the finite exact exponential/Gamma majorant. -/
theorem heat_energy_le (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
    (hD : 0 < 1 + 2 * γ - r) (T : ℝ) (hT : 0 < T) (x : X)
    (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
    (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hsecond : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y,
      (∫⁻ ω, ENNReal.ofReal (U ((s, ω), y) ^ 2) ∂P) ≤
        ENNReal.ofReal (B * Real.exp (ρ * s))) :
    AdmissibleJointFields.energy (TemporalNoise.timeMeasure.prod P) μ
      (K := RieszKernel.kernel γ p)
      (RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U) ≤
      ENNReal.ofReal (B * coefficient γ r C * Real.exp (ρ * T) *
        ((1 / ρ) ^ (2 * γ - r + 1) * Real.Gamma (2 * γ - r + 1))) := by
  have he := TimeWeightedHeatEnergy.energy_le P μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC T x U hU (fun s ↦ B * Real.exp (ρ * s))
    (fun _ ↦ mul_nonneg hB (Real.exp_pos _).le) hsecond
  exact he.trans (integral_le (2 * γ - r) ρ (coefficient γ r C) B T
    (by linarith) hρ (coefficient_nonneg γ r C hγ h2γr hC) hB hT)

end BCCK.HeatExponentialEnergy
