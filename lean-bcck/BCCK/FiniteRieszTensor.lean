module
public import BCCK.FiniteCovarianceTensor
public import BCCK.RieszProductCutoffs

/-! # Original finite Riesz covariance classes and genuine Sobolev tensors

Original heat assumptions and exact positive-order bounds derive all cutoff
prerequisites. Every full finite joint Riesz test defines an original Sobolev
tensor with its actual signed product potential and literal product G_(2γ)
covariance norm. Temporal whiteness and heat-chain estimates remain separate.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FiniteRieszTensor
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
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ

/-- The ORIGINAL full admissible joint test class on original finite spatial tuples. -/
abbrev TestSpace (n : ℕ) := AdmissibleTests.space (P n) (FiniteFactorKernel.measurable_kernel hRK n)
/-- Its actual covariance-null Hilbert completion. -/
abbrev Space (n : ℕ) := FiniteCovarianceTensor.Space μ hRK n

/-- Genuine onto finite tensor equivalence, with original Riesz cutoff requirements DERIVED. -/
def equivalence (n : ℕ) :
    PAM.OrderedWienerTensor.HilbertPower (RieszSobolev.Sobolev μ γ p hp) n ≃ₗᵢ[ℝ]
      Space μ p hp γ n :=
  FiniteCovarianceTensor.equivalence μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n

/-- An original full joint test defines its ACTUAL tensor of original Sobolev factors. -/
def ofTest (n : ℕ) (f : TestSpace μ p hp γ n) :
    PAM.OrderedWienerTensor.HilbertPower (RieszSobolev.Sobolev μ γ p hp) n :=
  FiniteCovarianceTensor.ofTest μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n f

/-- The canonical factorwise extended original Riesz transform on the original tensor power. -/
def physical (n : ℕ) :
    PAM.OrderedWienerTensor.HilbertPower (RieszSobolev.Sobolev μ γ p hp) n →ₗᵢ[ℝ] Lp ℝ 2 (P n) :=
  FiniteCovarianceTensor.physical μ hRK n

include hp hn hsym hCK hγ in
/-- Original finite covariance is the literal product of G_(2γ), including infinities. -/
theorem source_covariance (n : ℕ) (x y : Fin n → X) :
    AdmissibleTests.covariance (P n) (FiniteFactorKernel.kernel (K := RK) n) x y =
      ∏ i, RieszKernel.kernel (2*γ) p (x i) (y i) := by
  rw [FiniteFactorKernel.covariance_product μ hRK n]
  simp_rw [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK]

include hp hn hsym hCK hγ in
/-- The class is exactly the source-shaped full finite absolute product-covariance class. -/
theorem mem_testSpace_iff (n : ℕ) (f : (Fin n → X) → ℝ) :
    f ∈ TestSpace μ p hp γ n ↔ Measurable f ∧
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal |f x| * ENNReal.ofReal |f y| *
        (∏ i, RieszKernel.kernel (2*γ) p (x i) (y i)) ∂P n ∂P n) < ∞ := by
  rw [AdmissibleTests.mem_space_iff]
  unfold AdmissibleTests.energy
  simp_rw [source_covariance μ p hp hn hsym hCK γ hγ n]

/-- The tensor realizes the ACTUAL original signed product transform. -/
theorem physical_ofTest (n : ℕ) (f : TestSpace μ p hp γ n) :
    physical μ p hp γ n (ofTest μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n f) =
      AdmissiblePotential.transform (P n) (FiniteFactorKernel.measurable_kernel hRK n) f :=
  FiniteCovarianceTensor.physical_ofTest μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n f

/-- Its squared norm is exactly the literal original signed product G_(2γ) covariance. -/
theorem norm_ofTest_sq (n : ℕ) (f : TestSpace μ p hp γ n) :
    ‖ofTest μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n f‖ ^ 2 =
      ∫ x, ∫ y, (f : (Fin n → X) → ℝ) x * (f : (Fin n → X) → ℝ) y *
        (∏ i, RieszKernel.kernel (2*γ) p (x i) (y i)).toReal ∂P n ∂P n := by
  rw [ofTest, FiniteCovarianceTensor.norm_ofTest_sq, CovariancePairing.norm_transform_sq]
  simp_rw [source_covariance μ p hp hn hsym hCK γ hγ n]

/-- Original full product tests retain their literal pure Sobolev tensor. -/
theorem ofTest_productTest (n : ℕ) (f : Fin n → RieszSobolev.TestSpace μ γ p hp) :
    ofTest μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n (FiniteFactorKernel.productTest μ hRK n f) =
      PAM.OrderedWienerTensor.pureHilbert (RieszSobolev.Sobolev μ γ p hp)
        (fun i ↦ RieszSobolev.embed μ γ p hp (f i)) :=
  FiniteCovarianceTensor.ofTest_productTest μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n f
/-- The extended full joint realization agrees with canonical factorwise J on EVERY tensor. -/
theorem realization_equivalence (n : ℕ)
    (h : PAM.OrderedWienerTensor.HilbertPower (RieszSobolev.Sobolev μ γ p hp) n) :
    SobolevCompletion.realization
      (AdmissiblePotential.transform (P n) (FiniteFactorKernel.measurable_kernel hRK n))
      (equivalence μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n h) = physical μ p hp γ n h :=
  FiniteCovarianceTensor.realization_equivalence μ hRK
    (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n h

/-- The literal original product G_γ integral is the genuine tensor realization a.e. -/
theorem physical_ofTest_ae (n : ℕ) (f : TestSpace μ p hp γ n) :
    physical μ p hp γ n (ofTest μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n f) =ᵐ[P n]
      fun x ↦ ∫ y, (∏ i, RieszKernel.kernel γ p (x i) (y i)).toReal *
        (f : (Fin n → X) → ℝ) y ∂P n := by
  rw [physical_ofTest]
  filter_upwards [AdmissiblePotential.transform_ae_eq
    (P n) (FiniteFactorKernel.measurable_kernel hRK n) f] with x hx
  rw [hx]
  change (∫ y, (FiniteFactorKernel.kernel (K := RK) n x y).toReal *
    (f : (Fin n → X) → ℝ) y ∂P n) = _
  simp_rw [FiniteFactorKernel.kernel_product]

/-- Original full absolute product G_(2γ) energy controls the actual tensor norm. -/
theorem norm_ofTest_sq_le (n : ℕ) (f : TestSpace μ p hp γ n) :
    ‖ofTest μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n f‖ ^ 2 ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal |(f : (Fin n → X) → ℝ) x| *
        ENNReal.ofReal |(f : (Fin n → X) → ℝ) y| *
          (∏ i, RieszKernel.kernel (2*γ) p (x i) (y i)) ∂P n ∂P n).toReal := by
  simpa only [ofTest,AdmissibleTests.energy,source_covariance μ p hp hn hsym hCK γ hγ n] using
    FiniteCovarianceTensor.norm_ofTest_sq_le μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
      (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
      (RieszProductCutoffs.eventually_mem_cutoff μ) n f
end BCCK.FiniteRieszTensor
