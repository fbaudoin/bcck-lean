module
public import BCCK.GaussianDirectionalStein
public import PAM.GaussianFiniteLaw
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Integration by parts for actual centered finite Gaussian vectors

The actual covariance square-root law and its proved Gram identity transport
genuine finite-product integration by parts, retaining singular covariance.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianCovarianceStein
open ProbabilityTheory Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual finite Gaussian square-root law transports literal continuous expectations. -/
theorem integral_sqrt (n : ℕ) (X : Fin (n + 1) → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hm : ∀ i, ∫ ω, X i ω ∂P = 0)
    (f : (Fin (n + 1) → ℝ) → ℝ) (hf : Continuous f) :
    (∫ ω, f (fun i ↦ X i ω) ∂P) =
      ∫ z, f ((CFC.sqrt (PAM.GaussianFiniteLaw.covarianceMatrix (μ := P) X)) *ᵥ z)
        ∂FiniteGaussianStein.law (n + 1) := by
  have hl := PAM.GaussianFiniteLaw.hasLaw_sqrt_pi X hX hm
  have he := hl.integral_comp hf.aestronglyMeasurable
  change (∫ ω, f (fun i ↦ X i ω) ∂P) = _ at he
  rw [he]
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

/-- Ordinary Frechet-polynomial-growth integration by parts for actual centered Gaussian vectors,
including singular covariance; the original covariance column is retained exactly. -/
theorem covariance_stein (n : ℕ) (X : Fin (n + 1) → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hm : ∀ i, ∫ ω, X i ω ∂P = 0)
    (f : (Fin (n + 1) → ℝ) → ℝ)
    (L : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hf : ∀ y, HasFDerivAt f (L y) y) (hL : Continuous L)
    (C C' : ℝ) (k k' : ℕ)
    (hb : ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    (hdb : ∀ y, ‖L y‖ ≤ C' * (1 + ‖y‖) ^ k')
    (i : Fin (n + 1)) :
    (∫ ω, X i ω * f (fun j ↦ X j ω) ∂P) =
      ∫ ω, L (fun j ↦ X j ω) (fun j ↦ cov[X j, X i; P]) ∂P := by
  let : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S := CFC.sqrt (PAM.GaussianFiniteLaw.covarianceMatrix (μ := P) X)
  let A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    S.mulVecLin.toContinuousLinearMap
  let a : Fin (n + 1) → ℝ := fun j ↦ S i j
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun y ↦ (hf y).continuousAt)
  have ha : A a = (fun j ↦ cov[X j, X i; P]) := by
    ext j
    have hs := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M j i)
      (PAM.GaussianFiniteLaw.sqrt_gram X (fun j ↦ (hX.eval j).memLp_two))
    simpa only [A, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, a, S, Matrix.mul_apply, Matrix.transpose_apply,
      PAM.GaussianFiniteLaw.covarianceMatrix] using hs
  have hs := GaussianDirectionalStein.integral_form_mul_linear n a A f L hf hL C C' k k' hb hdb
  have hx := integral_sqrt n X hX hm (fun y ↦ y i * f y)
    ((continuous_apply i).mul hfc)
  have hy := integral_sqrt n X hX hm (fun y ↦ L y (fun j ↦ cov[X j, X i; P]))
    (hL.clm_apply continuous_const)
  change (∫ ω, X i ω * f (fun j ↦ X j ω) ∂P) =
    ∫ z, (A z) i * f (A z) ∂FiniteGaussianStein.law (n + 1) at hx
  change (∫ ω, L (fun j ↦ X j ω) (fun j ↦ cov[X j, X i; P]) ∂P) =
    ∫ z, L (A z) (fun j ↦ cov[X j, X i; P]) ∂FiniteGaussianStein.law (n + 1) at hy
  rw [hx, hy, ← ha]
  exact hs

end BCCK.GaussianCovarianceStein
