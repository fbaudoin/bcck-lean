module
public import BCCK.GaussianCovarianceStein
public import BCCK.IsonormalData

/-! # Ordinary cylinder integration by parts for ORIGINAL given isonormal noise

Finite laws and covariances are derived from the actual original given W.
Repeated and dependent directions are allowed. The relation of
smooth cylinders to the closed chaos-gradient domain is not treated in this file.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GivenGaussianStein
open ProbabilityTheory
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

/-- EVERY finite original given-W vector has its actual joint Gaussian law,
including repeated directions and the empty coordinate family. -/
theorem finite_gaussian (n : ℕ) (h : Fin n → TemporalNoise.Space H) :
    HasGaussianLaw (fun ω i ↦ D.W (h i) ω) P := by
  classical
  let s : Finset (TemporalNoise.Space H) := Finset.univ.image h
  let J : (s → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi
    (fun i ↦ ContinuousLinearMap.proj ⟨h i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  exact (D.gaussian.hasGaussianLaw s).map J

/-- The original centered given-W covariance is exactly its original Hilbert pairing. -/
theorem covariance_noise (h k : TemporalNoise.Space H) :
    cov[D.W h, D.W k; P] = inner ℝ h k := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [covariance_eq_sub (D.memLp h) (D.memLp k), D.centered, D.centered, mul_zero, sub_zero]
  exact D.pairing h k

/-- Ordinary Frechet-polynomial-growth cylinder integration by parts on the SAME original Ω/P.
No target integration-by-parts or new Gaussian law is supplied as a premise. -/
theorem integral_noise_mul (n : ℕ) (h : Fin (n + 1) → TemporalNoise.Space H)
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (L : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hf : ∀ y, HasFDerivAt f (L y) y) (hL : Continuous L)
    (C C' : ℝ) (k k' : ℕ)
    (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    (hdb : ∀ y, ‖L y‖ ≤ C' * (1 + ‖y‖) ^ k')
    (i : Fin (n + 1)) :
    (∫ ω, D.W (h i) ω * f (fun j ↦ D.W (h j) ω) ∂P) =
      ∫ ω, L (fun j ↦ D.W (h j) ω) (fun j ↦ inner ℝ (h j) (h i)) ∂P := by
  have he := GaussianCovarianceStein.covariance_stein n (fun j ↦ D.W (h j))
    (finite_gaussian D (n + 1) h) (fun j ↦ D.centered (h j)) f L hf hL C C' k k' hb hdb i
  simpa only [covariance_noise D] using he

end BCCK.GivenGaussianStein
