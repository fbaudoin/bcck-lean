module
public import BCCK.FundamentalColoredHalf

/-! # Scaling the exact extended finite-product covariance energy -/

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace BCCK.CovarianceFactorScale

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (K : X → X → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ∞)

omit [MeasurableSpace X] in
theorem kernel (n : ℕ) (x y : Fin n → X) :
    FiniteFactorKernel.kernel (K := fun x y ↦ a*K x y) n x y =
      a^n*FiniteFactorKernel.kernel (K := K) n x y := by
  simp only [FiniteFactorKernel.kernel_product,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

include ha
theorem covariance (x y : X) :
    AdmissibleTests.covariance μ (fun x y ↦ a*K x y) x y =
      (a*a)*AdmissibleTests.covariance μ K x y := by
  unfold AdmissibleTests.covariance
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ha ha)]
  apply lintegral_congr
  intro z
  change (a*K z x)*(a*K z y) = (a*a)*(K z x*K z y)
  ac_rfl

theorem energy (f : X → ℝ) :
    AdmissibleTests.energy μ (fun x y ↦ a*K x y) f = (a*a)*AdmissibleTests.energy μ K f := by
  have ha' := ENNReal.mul_ne_top ha ha
  unfold AdmissibleTests.energy
  simp_rw [covariance μ K a ha]
  rw [← lintegral_const_mul' _ _ ha']
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ ha']
  apply lintegral_congr
  intro y
  ac_rfl

variable (p : ℝ → X → X → ℝ) (β : ℝ)

theorem endpoint_energy (n : ℕ) (T : ℝ) (x y : X) :
    FundamentalColoredHalf.energy μ p β (K := fun x y ↦ a*K x y) n T x y =
      (a^n*a^n)*FundamentalColoredHalf.energy μ p β (K := K) n T x y := by
  have hfinite : a^n ≠ ∞ := ENNReal.pow_ne_top ha
  unfold FundamentalColoredHalf.energy ColoredHeatChainMeasure.energy
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hfinite hfinite)]
  apply lintegral_congr
  intro s
  have h : FiniteFactorKernel.kernel (K := fun x y ↦ a*K x y) n =
     fun x y ↦ a^n*FiniteFactorKernel.kernel (K := K) n x y := by
    funext x y
    exact kernel K a n x y
  rw [h,energy _ _ _ hfinite]

end BCCK.CovarianceFactorScale
