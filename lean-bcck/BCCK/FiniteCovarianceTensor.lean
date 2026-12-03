module
public import BCCK.FactorKernelTransport
public import BCCK.FiniteFactorKernel
public import BCCK.HilbertTensorTransport
public import BCCK.AdmissibleApproximation
public import BCCK.ProductCovarianceDensity
public import BCCK.FiniteProductL2Tensor
public import PAM.OrderedWienerScalarCompatibility

/-! # Full finite covariance completion and the original Hilbert tensor powers

All finite spatial covariance classes use original Pi measures and full tests.
Genuine product density and measure transport give onto tensor equivalences,
including actual scalar order zero. Pure full tests retain their literal raw
products. The extended realization is the canonical factorwise J embedding on
EVERY completed tensor; general raw joint tests are never confused with their
J-images. Time-white transport and colored heat estimates remain separate.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FiniteCovarianceTensor
section Pure
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem continuous_pure (n : ℕ) : Continuous (fun f : Fin n → H ↦
    PAM.OrderedWienerTensor.pure H f) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ht : Continuous (fun f : Fin (n+1) → H ↦ fun i : Fin n ↦ f i.succ) :=
      continuous_pi (fun i ↦ continuous_apply i.succ)
    exact TensorProduct.continuous_tmul.comp ((continuous_apply 0).prodMk (ih.comp ht))

private theorem continuous_pureHilbert (n : ℕ) : Continuous (fun f : Fin n → H ↦
    PAM.OrderedWienerTensor.pureHilbert H f) :=
  (Completion.continuous_coe _).comp (continuous_pure H n)
end Pure
namespace Scalar
variable {A : Type*} [MeasurableSpace A] [Subsingleton A]
  (μ : Measure A) [IsProbabilityMeasure μ] (a : A)

/-- The scalar-one factor on a genuine subsingleton probability carrier. -/
def kernel (_ _ : A) : ℝ≥0∞ := 1

omit [Subsingleton A] in
/-- The constant scalar factor is genuinely measurable. -/
theorem measurable_kernel : Measurable (Function.uncurry (kernel (A := A))) := measurable_const

include a in
/-- Every original scalar-carrier function is a full admissible test. -/
theorem admissible_all (f : A → ℝ) : AdmissibleTests.Admissible μ kernel f := by
  have hf : f = fun _ ↦ f a := funext (fun x ↦ congrArg f (Subsingleton.elim x a))
  rw [hf]
  refine ⟨measurable_const,?_⟩
  simp only [AdmissibleTests.energy, AdmissibleTests.covariance, kernel,
    lintegral_const, measure_univ, mul_one]
  finiteness

/-- The scalar-carrier potential is its genuine scalar coefficient. -/
theorem potential (f : A → ℝ) (x : A) : AdmissiblePotential.potential μ kernel f x = f a := by
  have hf : f = fun _ ↦ f a := funext (fun x ↦ congrArg f (Subsingleton.elim x a))
  conv_lhs => rw [hf]
  simp [AdmissiblePotential.potential,kernel]

/-- Original scalar coefficient on the subsingleton test carrier, not a spatial point vector. -/
def scalar : AdmissibleTests.space μ (measurable_kernel (A := A)) →ₗ[ℝ] ℝ where
  toFun f := (f : A → ℝ) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Its actual L² transform is its scalar constant on the original probability measure. -/
theorem transform_constant (f : AdmissibleTests.space μ (measurable_kernel (A := A))) :
    AdmissiblePotential.transform μ measurable_kernel f = Lp.const 2 μ ((f : A → ℝ) a) := by
  apply Lp.ext
  filter_upwards [AdmissiblePotential.transform_ae_eq μ measurable_kernel f,
    Lp.coeFn_const 2 μ ((f : A → ℝ) a)] with x hx hc
  exact (hx.trans (potential μ a (f : A → ℝ) x)).trans hc.symm

/-- Isometric transport of the SAME scalar transform-null completion to the real line. -/
def completed :
    SobolevCompletion.Hilbert (AdmissiblePotential.transform μ measurable_kernel) →ₗᵢ[ℝ] ℝ :=
  PAM.IsometricCompletionTransport.completed
    (AdmissiblePotential.transform μ measurable_kernel) (scalar μ a) (fun f ↦ by
      rw [transform_constant μ a]
      change ‖(f : A → ℝ) a‖ = ‖Lp.const 2 μ ((f : A → ℝ) a)‖
      rw [Lp.norm_const' (μ := μ) (c := (f : A → ℝ) a)
        (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]
      simp)

/-- Every original scalar test retains its actual scalar coefficient. -/
theorem completed_embed (f : AdmissibleTests.space μ (measurable_kernel (A := A))) :
    completed μ a (SobolevCompletion.embed (AdmissiblePotential.transform μ measurable_kernel) f) =
      (f : A → ℝ) a :=
  PAM.IsometricCompletionTransport.completed_mk _ _ _ f

/-- Original scalar constants prove onto-ness, with no density premise supplied. -/
theorem surjective_completed : Function.Surjective (completed μ a) := by
  intro c
  exact ⟨SobolevCompletion.embed (AdmissiblePotential.transform μ measurable_kernel)
    ⟨fun _ ↦ c,admissible_all μ a _⟩, completed_embed μ a _⟩

/-- The genuine onto scalar covariance completion equivalence. -/
def equivalence :
    SobolevCompletion.Hilbert (AdmissiblePotential.transform μ measurable_kernel) ≃ₗᵢ[ℝ] ℝ :=
  LinearIsometryEquiv.ofSurjective (completed μ a) (surjective_completed μ a)
end Scalar
open FiniteFactorKernel
section Completion
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ

/-- The ORIGINAL full joint covariance-null Hilbert completion at finite spatial order n. -/
abbrev Space (n : ℕ) :=
  SobolevCompletion.Hilbert (AdmissiblePotential.transform (P n) (measurable_kernel hK n))

/-- Genuine scalar order zero uses the actual probability empty-tuple measure. -/
def zero : PAM.OrderedWienerTensor.HilbertPower Base 0 ≃ₗᵢ[ℝ] Space μ hK 0 := by
  exact (PAM.OrderedWienerFull.scalarEquiv Base).trans (Scalar.equivalence (P 0) Fin.elim0).symm

/-- All original algebraic zeroth scalars retain their original constant test class. -/
theorem zero_scalar (c : ℝ) :
    zero μ hK (PAM.OrderedWienerFull.embedScalar Base c) =
      SobolevCompletion.embed (AdmissiblePotential.transform (P 0) (measurable_kernel hK 0))
        ⟨fun _ ↦ c, Scalar.admissible_all (P 0) Fin.elim0 _⟩ := by
  apply (Scalar.equivalence (P 0) Fin.elim0).injective
  change (Scalar.equivalence (P 0) Fin.elim0)
    ((Scalar.equivalence (P 0) Fin.elim0).symm
      (PAM.OrderedWienerFull.scalarEquiv Base (PAM.OrderedWienerFull.embedScalar Base c))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change PAM.OrderedWienerFull.scalar Base (PAM.OrderedWienerFull.embedScalar Base c) =
    Scalar.completed (P 0) Fin.elim0
      (SobolevCompletion.embed (AdmissiblePotential.transform (P 0) Scalar.measurable_kernel)
        ⟨fun _ ↦ c, Scalar.admissible_all (P 0) Fin.elim0 _⟩)
  rw [PAM.OrderedWienerFull.scalar_coe,Scalar.completed_embed]
variable (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)

local instance tensorBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Base ⊗[ℝ] Space μ hK n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Base ⊗[ℝ] Space μ hK n)
local instance completedTensorNormedSpace (n : ℕ) :
    NormedSpace ℝ (Completion (Base ⊗[ℝ] Space μ hK n)) :=
  Completion.instNormedSpace ℝ (Base ⊗[ℝ] Space μ hK n)

/-- Actual two-factor full-joint density, using DERIVED finite tuple cutoff admissibility. -/
abbrev productEquivalence (n : ℕ) :=
  ProductCovarianceDensity.equivalence μ (P n) hK (measurable_kernel hK n)
    S (fun k ↦ cutoff n (S k)) hS (fun k ↦ measurableSet_cutoff n (hS k))
    hadmS (fun k ↦ admissible_cutoff μ hK (hadmS k) n)
    hcover (eventually_mem_cutoff S hcover n)

local notation "PQ" => productEquivalence μ hK S hS hadmS hcover

/-- The genuine original Pi split transports the actual product covariance completion. -/
def fromProduct (n : ℕ) : Completion (Base ⊗[ℝ] Space μ hK n) ≃ₗᵢ[ℝ] Space μ hK (n+1) :=
  (PQ n).symm.trans
    (FactorKernelTransport.equivalence (P (n+1)) (μ.prod (P n))
      (FiniteProductL2Tensor.split n) (FiniteProductL2Tensor.measurePreserving_split μ n)
      (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n)))

local notation "FP" => fromProduct μ hK S hS hadmS hcover

/-- One onto tensor step, retaining the actual original full covariance class. -/
def step (n : ℕ)
    (R : PAM.OrderedWienerTensor.HilbertPower Base n ≃ₗᵢ[ℝ] Space μ hK n) :
    PAM.OrderedWienerTensor.HilbertPower Base (n+1) ≃ₗᵢ[ℝ] Space μ hK (n+1) :=
  ((PAM.TensorCompletion.right (E := Base) (F := PAM.OrderedWienerTensor.Power Base n)).trans
    (GivenChronologicalRows.completionEquivalence
      (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℝ Base) R))).trans (FP n)

/-- A genuine pair of original full tests retains its literal factor tensor. -/
theorem productEquivalence_symm_tmul (n : ℕ)
    (f : AdmissibleTests.space μ hK)
    (g : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    (PQ n).symm (((SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f ⊗ₜ[ℝ]
      SobolevCompletion.embed (AdmissiblePotential.transform (P n) (measurable_kernel hK n)) g :
        Base ⊗[ℝ] Space μ hK n)) : Completion (Base ⊗[ℝ] Space μ hK n)) =
      SobolevCompletion.embed (AdmissiblePotential.transform (μ.prod (P n))
        (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n)))
        (ProductFactorKernel.test μ (P n) hK (measurable_kernel hK n) f g) := by
  apply (PQ n).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  change ProductCovarianceDensity.tensor μ (P n) hK (measurable_kernel hK n)
    S (fun k ↦ cutoff n (S k)) hS (fun k ↦ measurableSet_cutoff n (hS k))
    hadmS (fun k ↦ admissible_cutoff μ hK (hadmS k) n)
    hcover (eventually_mem_cutoff S hcover n)
      (SobolevCompletion.embed _ (ProductFactorKernel.test μ (P n) hK
        (measurable_kernel hK n) f g)) = _
  rw [ProductCovarianceDensity.tensor_embed,ProductCovarianceDensity.tensorTest_product]
  simp only [ProductCovarianceTensor.rawTensor, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

/-- Original factor tests retain the literal split full joint product test. -/
theorem fromProduct_tmul (n : ℕ)
    (f : AdmissibleTests.space μ hK)
    (g : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    FP n (((SobolevCompletion.embed (AdmissiblePotential.transform μ hK) f ⊗ₜ[ℝ]
      SobolevCompletion.embed (AdmissiblePotential.transform (P n) (measurable_kernel hK n)) g :
        Base ⊗[ℝ] Space μ hK n)) : Completion (Base ⊗[ℝ] Space μ hK n)) =
      SobolevCompletion.embed (AdmissiblePotential.transform (P (n+1)) (measurable_kernel hK (n+1)))
        (FactorKernelTransport.pullTest (P (n+1)) (μ.prod (P n)) (FiniteProductL2Tensor.split n)
          (FiniteProductL2Tensor.measurePreserving_split μ n)
          (ProductFactorKernel.measurable_kernel hK (measurable_kernel hK n))
          (ProductFactorKernel.test μ (P n) hK (measurable_kernel hK n) f g)) := by
  rw [fromProduct, LinearIsometryEquiv.trans_apply, productEquivalence_symm_tmul]
  exact FactorKernelTransport.completed_embed _ _ _ _ _ _

/-- The completed tensor step retains every algebraic first-factor/tail tensor. -/
theorem step_tmul (n : ℕ)
    (R : PAM.OrderedWienerTensor.HilbertPower Base n ≃ₗᵢ[ℝ] Space μ hK n)
    (f : Base) (g : PAM.OrderedWienerTensor.Power Base n) :
    step μ hK S hS hadmS hcover n R
      ((f ⊗ₜ[ℝ] g : Base ⊗[ℝ] PAM.OrderedWienerTensor.Power Base n) :
        Completion (Base ⊗[ℝ] PAM.OrderedWienerTensor.Power Base n)) =
      FP n ((f ⊗ₜ[ℝ] R (g : PAM.OrderedWienerTensor.HilbertPower Base n) :
        Base ⊗[ℝ] Space μ hK n) : Completion (Base ⊗[ℝ] Space μ hK n)) := by
  change FP n (GivenChronologicalRows.completionEquivalence
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℝ Base) R)
    (PAM.TensorCompletion.rightMap _)) = _
  have hh := PAM.TensorCompletion.rightMap_tmul f g
  have hc := GivenChronologicalRows.completionEquivalence_coe
    (E := Base ⊗[ℝ] PAM.OrderedWienerTensor.HilbertPower Base n)
    (F := Base ⊗[ℝ] Space μ hK n)
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℝ Base) R)
    (f ⊗ₜ[ℝ] (g : PAM.OrderedWienerTensor.HilbertPower Base n))
  have he := (congrArg (GivenChronologicalRows.completionEquivalence
    (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℝ Base) R)) hh).trans hc
  exact congrArg (FP n) he

/-- Genuine onto equivalence at EVERY finite order on the ORIGINAL full joint classes. -/
def equivalence : (n : ℕ) →
    PAM.OrderedWienerTensor.HilbertPower Base n ≃ₗᵢ[ℝ] Space μ hK n
  | 0 => zero μ hK
  | n+1 => step μ hK S hS hadmS hcover n (equivalence n)
/-- Every finite pure original full-test tensor retains its literal full joint product class. -/
theorem equivalence_productTest (n : ℕ) (f : Fin n → AdmissibleTests.space μ hK) :
    equivalence μ hK S hS hadmS hcover n
      (PAM.OrderedWienerTensor.pureHilbert Base
        (fun i ↦ SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i))) =
      SobolevCompletion.embed (AdmissiblePotential.transform (P n) (measurable_kernel hK n))
        (productTest μ hK n f) := by
  induction n with
  | zero => exact zero_scalar μ hK 1
  | succ n ih =>
    let f0 := SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f 0)
    let tail : Fin n → Base := fun i ↦
      SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i.succ)
    have hs := step_tmul μ hK S hS hadmS hcover n
      (equivalence μ hK S hS hadmS hcover n) f0 (PAM.OrderedWienerTensor.pure Base tail)
    have hi := congrArg (fun v : Space μ hK n ↦
      FP n ((f0 ⊗ₜ[ℝ] v : Base ⊗[ℝ] Space μ hK n) : Completion (Base ⊗[ℝ] Space μ hK n)))
      (ih (fun i ↦ f i.succ))
    exact hs.trans (hi.trans (fromProduct_tmul μ hK S hS hadmS hcover n (f 0)
      (productTest μ hK n (fun i ↦ f i.succ))))
/-- The canonical factorwise J realization of the ORIGINAL Hilbert tensor power. -/
def physical (n : ℕ) : PAM.OrderedWienerTensor.HilbertPower Base n →ₗᵢ[ℝ] Lp ℝ 2 (P n) :=
  (FiniteProductL2Tensor.equivalence μ n).toLinearIsometry.comp
    (HilbertTensorTransport.completedMap (E := Base) (F := Lp ℝ 2 μ)
      (SobolevCompletion.realization (AdmissiblePotential.transform μ hK)) n)

/-- Pure original full tests have exactly the product of actual original factor transforms. -/
theorem physical_pureTest_ae (n : ℕ) (f : Fin n → AdmissibleTests.space μ hK) :
    physical μ hK n (PAM.OrderedWienerTensor.pureHilbert Base
      (fun i ↦ SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i))) =ᵐ[P n]
      fun x ↦ ∏ i, AdmissiblePotential.transform μ hK (f i) (x i) := by
  have he : physical μ hK n (PAM.OrderedWienerTensor.pureHilbert Base
      (fun i ↦ SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i))) =
      FiniteProductL2Tensor.equivalence μ n (PAM.OrderedWienerTensor.pureHilbert (Lp ℝ 2 μ)
        (fun i ↦ AdmissiblePotential.transform μ hK (f i))) := by
    change FiniteProductL2Tensor.equivalence μ n
      (HilbertTensorTransport.completedMap _ n (PAM.OrderedWienerTensor.pureHilbert Base _)) = _
    rw [HilbertTensorTransport.completedMap_pure]
    simp only [SobolevCompletion.realization_embed]
  rw [he]
  exact FiniteProductL2Tensor.equivalence_pure_ae μ n _

/-- The extended full joint J equals the canonical factorwise J on EVERY original tensor. -/
theorem realization_equivalence (n : ℕ)
    (h : PAM.OrderedWienerTensor.HilbertPower Base n) :
    SobolevCompletion.realization (AdmissiblePotential.transform (P n) (measurable_kernel hK n))
      (equivalence μ hK S hS hadmS hcover n h) = physical μ hK n h := by
  let EQ := equivalence μ hK S hS hadmS hcover n
  let JN := SobolevCompletion.realization
    (AdmissiblePotential.transform (P n) (measurable_kernel hK n))
  have hraw (f : Fin n → AdmissibleTests.space μ hK) :
      JN (EQ (PAM.OrderedWienerTensor.pureHilbert Base
        (fun i ↦ SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i)))) =
      physical μ hK n (PAM.OrderedWienerTensor.pureHilbert Base
        (fun i ↦ SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i))) := by
    change SobolevCompletion.realization _
      (equivalence μ hK S hS hadmS hcover n (PAM.OrderedWienerTensor.pureHilbert Base _)) = _
    rw [equivalence_productTest, SobolevCompletion.realization_embed]
    apply Lp.ext
    exact (transform_productTest_ae μ hK n f).trans (physical_pureTest_ae μ hK n f).symm
  have hd := DenseRange.piMap (fun _ : Fin n ↦ SobolevCompletion.denseRange_embed
    (AdmissiblePotential.transform μ hK))
  have hl : Continuous (fun v : Fin n → Base ↦ JN (EQ
      (PAM.OrderedWienerTensor.pureHilbert Base v))) :=
    JN.continuous.comp (EQ.continuous.comp (continuous_pureHilbert Base n))
  have hr : Continuous (fun v : Fin n → Base ↦ physical μ hK n
      (PAM.OrderedWienerTensor.pureHilbert Base v)) :=
    (physical μ hK n).continuous.comp (continuous_pureHilbert Base n)
  have hall (v : Fin n → Base) : JN (EQ (PAM.OrderedWienerTensor.pureHilbert Base v)) =
      physical μ hK n (PAM.OrderedWienerTensor.pureHilbert Base v) :=
    hd.induction_on v (isClosed_eq hl hr) hraw
  have he := PAM.OrderedWienerTensor.continuousLinearMap_ext_pure Base
    (JN.toContinuousLinearMap.comp EQ.toLinearIsometry.toContinuousLinearMap)
    (physical μ hK n).toContinuousLinearMap hall
  exact congrArg (fun L ↦ L h) he

/-- A genuine original full joint test defines its actual original Hilbert tensor. -/
def ofTest (n : ℕ) (f : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    PAM.OrderedWienerTensor.HilbertPower Base n :=
  (equivalence μ hK S hS hadmS hcover n).symm
    (SobolevCompletion.embed (AdmissiblePotential.transform (P n) (measurable_kernel hK n)) f)

/-- The tensor realizes the ACTUAL original signed potential, not the raw supplied function. -/
theorem physical_ofTest (n : ℕ) (f : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    physical μ hK n (ofTest μ hK S hS hadmS hcover n f) =
      AdmissiblePotential.transform (P n) (measurable_kernel hK n) f := by
  rw [← realization_equivalence μ hK S hS hadmS hcover n, ofTest,
    LinearIsometryEquiv.apply_symm_apply, SobolevCompletion.realization_embed]
/-- Literal full product tests retain precisely their original pure tensor. -/
theorem ofTest_productTest (n : ℕ) (f : Fin n → AdmissibleTests.space μ hK) :
    ofTest μ hK S hS hadmS hcover n (productTest μ hK n f) =
      PAM.OrderedWienerTensor.pureHilbert Base
        (fun i ↦ SobolevCompletion.embed (AdmissiblePotential.transform μ hK) (f i)) := by
  apply (equivalence μ hK S hS hadmS hcover n).injective
  rw [ofTest, LinearIsometryEquiv.apply_symm_apply, equivalence_productTest]

/-- The actual tensor norm is exactly the original signed-transform norm. -/
theorem norm_ofTest_sq (n : ℕ) (f : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    ‖ofTest μ hK S hS hadmS hcover n f‖ ^ 2 =
      ‖AdmissiblePotential.transform (P n) (measurable_kernel hK n) f‖ ^ 2 := by
  rw [ofTest, LinearIsometryEquiv.norm_map, SobolevCompletion.norm_embed_sq]

/-- Actual original absolute covariance energy controls the genuine tensor norm. -/
theorem norm_ofTest_sq_le (n : ℕ) (f : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    ‖ofTest μ hK S hS hadmS hcover n f‖ ^ 2 ≤
      (AdmissibleTests.energy (P n) (kernel (K := K) n) f).toReal := by
  rw [norm_ofTest_sq]
  exact AdmissibleApproximation.norm_transform_sq_le (P n) (measurable_kernel hK n) f
/-- Original full joint-test addition is retained by the genuine tensor constructor. -/
theorem ofTest_add (n : ℕ) (f g : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    ofTest μ hK S hS hadmS hcover n (f+g) =
      ofTest μ hK S hS hadmS hcover n f + ofTest μ hK S hS hadmS hcover n g := by
  simp only [ofTest, map_add]

/-- Original real scalar coefficients are retained by the genuine tensor constructor. -/
theorem ofTest_smul (n : ℕ) (c : ℝ)
    (f : AdmissibleTests.space (P n) (measurable_kernel hK n)) :
    ofTest μ hK S hS hadmS hcover n (c • f) = c • ofTest μ hK S hS hadmS hcover n f := by
  simp only [ofTest, map_smul]
end Completion
end BCCK.FiniteCovarianceTensor
