module

public import PAM.GaussianFiniteLaw
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.IdentDistrib

/-! # Joint laws of actual centered Gaussian coordinate fields -/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace PAM.GaussianProcessLaw

variable {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
variable {μ : Measure A} {ν : Measure B}

/-- Equal actual centered covariances identify every finite Gaussian coordinate law. -/
theorem finite (X : I → A → ℝ) (Y : I → B → ℝ)
    (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y ν)
    (hmX : ∀ i, (∫ a, X i a ∂μ) = 0) (hmY : ∀ i, (∫ b, Y i b ∂ν) = 0)
    (hc : ∀ i j, cov[X i, X j; μ] = cov[Y i, Y j; ν]) (S : Finset I) :
    IdentDistrib (fun a (i : S) ↦ X i a) (fun b (i : S) ↦ Y i b) μ ν := by
  classical
  have hx := GaussianFiniteLaw.hasLaw_sqrt_pi (fun i : S ↦ X i)
    (hX.hasGaussianLaw S) (fun i ↦ hmX i)
  have hy := GaussianFiniteLaw.hasLaw_sqrt_pi (fun i : S ↦ Y i)
    (hY.hasGaussianLaw S) (fun i ↦ hmY i)
  have he : GaussianFiniteLaw.covarianceMatrix (μ := μ) (fun i : S ↦ X i) =
      GaussianFiniteLaw.covarianceMatrix (μ := ν) (fun i : S ↦ Y i) := by
    ext i j
    exact hc i j
  rw [he] at hx
  exact ⟨hx.aemeasurable, hy.aemeasurable, hx.map_eq.trans hy.map_eq.symm⟩

/-- The same equality identifies the entire product-valued Gaussian field, with no
countability or covariance nondegeneracy restriction on its coordinate index. -/
theorem joint (X : I → A → ℝ) (Y : I → B → ℝ)
    (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y ν)
    (hmX : ∀ i, (∫ a, X i a ∂μ) = 0) (hmY : ∀ i, (∫ b, Y i b ∂ν) = 0)
    (hc : ∀ i j, cov[X i, X j; μ] = cov[Y i, Y j; ν])
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) :
    IdentDistrib (fun a i ↦ X i a) (fun b i ↦ Y i b) μ ν := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hx' := measurable_pi_iff.mpr hx
  have hy' := measurable_pi_iff.mpr hy
  refine ⟨hx'.aemeasurable, hy'.aemeasurable, ?_⟩
  apply IsProjectiveLimit.unique
    (P := fun S : Finset I ↦ μ.map (fun a (i : S) ↦ X i a))
  · intro S
    rw [Measure.map_map (Finset.measurable_restrict S) hx']
    rfl
  · intro S
    rw [Measure.map_map (Finset.measurable_restrict S) hy']
    exact (finite X Y hX hY hmX hmY hc S).map_eq.symm

end PAM.GaussianProcessLaw
