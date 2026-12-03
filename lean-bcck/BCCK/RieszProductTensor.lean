module
public import BCCK.ProductCovarianceDensity
public import BCCK.RieszProductCutoffs

/-! # Original two-factor Riesz covariance completion and literal factor tensor

Original heat assumptions and the exact positive-order range derive the
admissible exhaustive cutoffs. The full joint covariance-null completion is
then onto the tensor of the original Sobolev spaces, with its literal product
G_(2γ) covariance. No finite-product or temporal white-noise claim is made.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.RieszProductTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r)

/-- Actual full joint completion equivalence with all original cutoffs DERIVED. -/
abbrev completionEquivalence :=
  ProductCovarianceDensity.equivalence μ μ
    (RieszKernel.measurable γ p hp) (RieszKernel.measurable γ p hp)
    (spanningSets μ) (spanningSets μ)
    (measurableSet_spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) (RieszProductCutoffs.eventually_mem_cutoff μ)

include hp hn hsym hCK hγ in
/-- Literal original G_(2γ) covariance in each spatial coordinate, without diagonal edits. -/
theorem source_covariance (a b : X × X) :
    AdmissibleTests.covariance (μ.prod μ)
      (ProductFactorKernel.kernel (K := RieszKernel.kernel γ p) (L := RieszKernel.kernel γ p)) a b =
      RieszKernel.kernel (2*γ) p a.1 b.1 * RieszKernel.kernel (2*γ) p a.2 b.2 := by
  rw [ProductFactorKernel.covariance μ μ (RieszKernel.measurable γ p hp)
    (RieszKernel.measurable γ p hp)]
  simp_rw [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK]

local instance tensorBoundedSMul : IsBoundedSMul ℝ
    (RieszSobolev.Sobolev μ γ p hp ⊗[ℝ] RieszSobolev.Sobolev μ γ p hp) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
    (E := RieszSobolev.Sobolev μ γ p hp ⊗[ℝ] RieszSobolev.Sobolev μ γ p hp)
local instance completedTensorNormedSpace : NormedSpace ℝ
    (Completion (RieszSobolev.Sobolev μ γ p hp ⊗[ℝ] RieszSobolev.Sobolev μ γ p hp)) :=
  Completion.instNormedSpace ℝ
    (RieszSobolev.Sobolev μ γ p hp ⊗[ℝ] RieszSobolev.Sobolev μ γ p hp)

/-- The SAME constructed equivalence typed in the ORIGINAL source Sobolev factor spaces. -/
def equivalence :
    SobolevCompletion.Hilbert (AdmissiblePotential.transform (μ.prod μ)
      (ProductFactorKernel.measurable_kernel (RieszKernel.measurable γ p hp)
        (RieszKernel.measurable γ p hp))) ≃ₗᵢ[ℝ]
      Completion (RieszSobolev.Sobolev μ γ p hp ⊗[ℝ] RieszSobolev.Sobolev μ γ p hp) := by
  exact completionEquivalence μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
end BCCK.RieszProductTensor
