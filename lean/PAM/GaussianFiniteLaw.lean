module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Independent-coordinate representation of finite centered Gaussian laws

The covariance square root works for positive semidefinite matrices, including singular matrices.
Neither positive definiteness nor entrywise nonnegativity is required.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace PAM.GaussianFiniteLaw

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- The actual covariance matrix retains the signs of all cross covariances. -/
def covarianceMatrix (X : ι → Ω → ℝ) : Matrix ι ι ℝ := fun i j ↦ cov[X i, X j; μ]

omit [DecidableEq ι] in
/-- Every finite square-integrable covariance matrix is positive semidefinite. -/
theorem posSemidef_covarianceMatrix [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) : (covarianceMatrix (μ := μ) X).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [covarianceMatrix, conjTranspose_apply, covariance_comm]
  · intro x
    have h := covarianceBilin_self_nonneg
      (μ := μ.map (fun ω ↦ toLp 2 (X · ω))) (toLp 2 x)
    rw [covarianceBilin_apply_pi hX] at h
    simpa [covarianceMatrix, dotProduct, mulVec, Finset.mul_sum, mul_assoc,
      mul_left_comm, mul_comm] using h

/-- A centered jointly Gaussian vector has the multivariate law of its actual covariance. -/
theorem hasLaw_multivariate (X : ι → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    HasLaw (fun ω ↦ toLp 2 (X · ω))
      (multivariateGaussian 0 (covarianceMatrix (μ := μ) X)) μ := by
  have := hX.isProbabilityMeasure
  have hmem (i : ι) := (hX.eval i).memLp_two
  have hG := hX.toLp_pi 2
  have := hG.isGaussian_map
  refine ⟨hG.aemeasurable, IsGaussian.ext ?_ ?_⟩
  · change (∫ x, x ∂μ.map (fun ω ↦ toLp 2 (X · ω))) =
      ∫ x, x ∂multivariateGaussian 0 (covarianceMatrix (μ := μ) X)
    rw [integral_id_multivariateGaussian]
    calc
      _ = ∫ ω, toLp 2 (X · ω) ∂μ :=
        integral_map hG.aemeasurable aestronglyMeasurable_id
      _ = 0 := ?_
    ext i
    simpa using (EuclideanSpace.proj i).integral_comp_comm hG.integrable |>.symm.trans
      (hmean i)
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply, OrthonormalBasis.coe_toBasis]
    rw [covarianceBilin_apply_basisFun hmem,
      covarianceBilin_multivariateGaussian (posSemidef_covarianceMatrix X hmem)]
    simp [covarianceMatrix]

/-- The square-root realization uses independent standard Gaussian coordinates. -/
theorem multivariate_eq_map_pi (S : Matrix ι ι ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ ι) S =
      (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
        (fun z ↦ toLp 2 ((CFC.sqrt S) *ᵥ z)) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, zero_add, toEuclideanCLM_toLp]

/-- An actual centered Gaussian vector is represented in law by its covariance square root.
The representation is proved, rather than supplied as a hypothesis. -/
theorem hasLaw_sqrt (X : ι → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    HasLaw (fun ω ↦ toLp 2 (X · ω))
      ((Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
        (fun z ↦ toLp 2 ((CFC.sqrt (covarianceMatrix (μ := μ) X)) *ᵥ z))) μ := by
  rw [← multivariate_eq_map_pi]
  exact hasLaw_multivariate X hX hmean

/-- The same proved representation in ordinary coordinate-function space. -/
theorem hasLaw_sqrt_pi (X : ι → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    HasLaw (fun ω i ↦ X i ω)
      ((Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
        (fun z ↦ (CFC.sqrt (covarianceMatrix (μ := μ) X)) *ᵥ z)) μ := by
  have hm : HasLaw (ofLp : EuclideanSpace ℝ ι → (ι → ℝ))
      ((Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
        (fun z ↦ (CFC.sqrt (covarianceMatrix (μ := μ) X)) *ᵥ z))
      ((Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).map
        (fun z ↦ toLp 2 ((CFC.sqrt (covarianceMatrix (μ := μ) X)) *ᵥ z))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  exact hm.comp (hasLaw_sqrt X hX hmean)

/-- The realization coefficients preserve every covariance entry exactly, even at zero rank. -/
theorem sqrt_gram [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) :
    CFC.sqrt (covarianceMatrix (μ := μ) X) *
      (CFC.sqrt (covarianceMatrix (μ := μ) X)).transpose = covarianceMatrix (μ := μ) X := by
  have hs : (CFC.sqrt (covarianceMatrix (μ := μ) X)).transpose =
      CFC.sqrt (covarianceMatrix (μ := μ) X) := by
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (covarianceMatrix (μ := μ) X)).posSemidef.isHermitian
  rw [hs, CFC.sqrt_mul_sqrt_self _ (posSemidef_covarianceMatrix X hX).nonneg]

end PAM.GaussianFiniteLaw
