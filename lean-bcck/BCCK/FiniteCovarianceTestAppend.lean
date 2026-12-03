module
public import BCCK.FiniteCovarianceTensor
public import BCCK.TupleAppendMeasure
public import BCCK.CompletedTensorAppend
public import BCCK.ScalarTensorAppend
/-! # Actual products of arbitrary full spatial covariance tests and tensor append

Original finite Pi coordinates split exactly into their prefix and suffix.
The literal product factor retains its extended covariance and absolute energy,
so arbitrary full admissible factors give a genuine full joint test. Its actual
signed potential and canonical Hilbert-tensor reading concatenate through the
proved original scalar realization. Singular/infinite kernels and degree zero
retain their original conventions; no smaller elementary-test class is used.
-/
@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FiniteCovarianceTestAppend
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "Kn" => FiniteFactorKernel.kernel (K := K)
local notation "hKn" => FiniteFactorKernel.measurable_kernel hK

/-- The original finite factor kernel splits literally, including infinity values. -/
theorem kernel_append (n m : ℕ) : Kn (n+m) =
    FactorKernelTransport.kernel (TupleAppendMeasure.split n m)
      (K := ProductFactorKernel.kernel (K := Kn n) (L := Kn m)) := by
  funext x y
  simp only [FiniteFactorKernel.kernel_product,FactorKernelTransport.kernel,
    ProductFactorKernel.kernel,TupleAppendMeasure.split_apply]
  exact Fin.prod_univ_add _

/-- Literal product of the two original tuple tests. -/
def raw {n m : ℕ} (f : (Fin n → X) → ℝ) (g : (Fin m → X) → ℝ)
    (x : Fin (n+m) → X) : ℝ :=
  f (TupleAppendMeasure.split n m x).1 * g (TupleAppendMeasure.split n m x).2

/-- The product uses exactly the original prefix/suffix coordinate restrictions. -/
theorem raw_apply {n m : ℕ} (f : (Fin n → X) → ℝ) (g : (Fin m → X) → ℝ)
    (x : Fin (n+m) → X) :
    raw f g x = f (fun i ↦ x (i.castAdd m)) * g (fun j ↦ x (j.natAdd n)) := by
  rw [raw,TupleAppendMeasure.split_apply]

include hK in
/-- Actual extended absolute energies multiply, without a finiteness premise. -/
theorem energy_raw {n m : ℕ} (f : (Fin n → X) → ℝ) (g : (Fin m → X) → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    AdmissibleTests.energy (P (n+m)) (Kn (n+m)) (raw f g) =
      AdmissibleTests.energy (P n) (Kn n) f * AdmissibleTests.energy (P m) (Kn m) g := by
  rw [kernel_append]
  have hm : Measurable (fun q : (Fin n → X) × (Fin m → X) ↦ f q.1*g q.2) := by fun_prop
  exact (FactorKernelTransport.energy (P (n+m)) ((P n).prod (P m))
    (TupleAppendMeasure.split n m) (TupleAppendMeasure.measurePreserving_split μ n m)
    (ProductFactorKernel.measurable_kernel (hKn n) (hKn m)) hm).trans
      (ProductFactorKernel.energy (P n) (P m) (hKn n) (hKn m) hf hg)

/-- Arbitrary full admissible tuple factors give an actual full joint admissible test. -/
def test (n m : ℕ) (f : AdmissibleTests.space (P n) (hKn n))
    (g : AdmissibleTests.space (P m) (hKn m)) : AdmissibleTests.space (P (n+m)) (hKn (n+m)) :=
  ⟨raw (f : (Fin n → X) → ℝ) (g : (Fin m → X) → ℝ), by
    refine ⟨(f.property.1.comp (TupleAppendMeasure.split n m).measurable.fst).mul
      (g.property.1.comp (TupleAppendMeasure.split n m).measurable.snd),?_⟩
    rw [energy_raw μ hK _ _ f.property.1 g.property.1]
    exact ENNReal.mul_lt_top f.property.2 g.property.2⟩

/-- The literal signed product potential retains the original Bochner convention. -/
theorem potential_raw {n m : ℕ} (f : (Fin n → X) → ℝ) (g : (Fin m → X) → ℝ)
    (x : Fin (n+m) → X) :
    AdmissiblePotential.potential (P (n+m)) (Kn (n+m)) (raw f g) x =
      AdmissiblePotential.potential (P n) (Kn n) f (TupleAppendMeasure.split n m x).1 *
        AdmissiblePotential.potential (P m) (Kn m) g (TupleAppendMeasure.split n m x).2 := by
  rw [kernel_append]
  exact (FactorKernelTransport.potential (P (n+m)) ((P n).prod (P m))
    (TupleAppendMeasure.split n m) (TupleAppendMeasure.measurePreserving_split μ n m)
    (fun q ↦ f q.1*g q.2) x).trans
      (ProductFactorKernel.potential (P n) (P m) f g (TupleAppendMeasure.split n m x))

include hK in
/-- Genuine extended covariance factors under the actual tuple split. -/
theorem covariance_append (n m : ℕ) (x y : Fin (n+m) → X) :
    AdmissibleTests.covariance (P (n+m)) (Kn (n+m)) x y =
      AdmissibleTests.covariance (P n) (Kn n)
        (TupleAppendMeasure.split n m x).1 (TupleAppendMeasure.split n m y).1 *
      AdmissibleTests.covariance (P m) (Kn m)
        (TupleAppendMeasure.split n m x).2 (TupleAppendMeasure.split n m y).2 := by
  rw [kernel_append]
  exact (FactorKernelTransport.covariance (P (n+m)) ((P n).prod (P m))
    (TupleAppendMeasure.split n m) (TupleAppendMeasure.measurePreserving_split μ n m)
    (ProductFactorKernel.measurable_kernel (hKn n) (hKn m)) x y).trans
      (ProductFactorKernel.covariance (P n) (P m) (hKn n) (hKn m)
        (TupleAppendMeasure.split n m x) (TupleAppendMeasure.split n m y))

/-- The genuine full-test transform has the actual product representative. -/
theorem transform_test_ae (n m : ℕ) (f : AdmissibleTests.space (P n) (hKn n))
    (g : AdmissibleTests.space (P m) (hKn m)) :
    AdmissiblePotential.transform (P (n+m)) (hKn (n+m)) (test μ hK n m f g) =ᵐ[P (n+m)]
      fun x ↦ AdmissiblePotential.transform (P n) (hKn n) f
        (fun i ↦ x (i.castAdd m)) * AdmissiblePotential.transform (P m) (hKn m) g
          (fun j ↦ x (j.natAdd n)) := by
  have hm := TupleAppendMeasure.measurePreserving_split μ n m
  have hf := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_fst (μ := P n) (ν := P m)).ae_eq_comp
      (AdmissiblePotential.transform_ae_eq (P n) (hKn n) f))
  have hg := hm.quasiMeasurePreserving.ae_eq_comp
    ((Measure.quasiMeasurePreserving_snd (μ := P n) (ν := P m)).ae_eq_comp
      (AdmissiblePotential.transform_ae_eq (P m) (hKn m) g))
  filter_upwards [AdmissiblePotential.transform_ae_eq (P (n+m)) (hKn (n+m))
    (test μ hK n m f g),hf,hg] with x hx hf hg
  simp only [Function.comp_apply,TupleAppendMeasure.split_apply] at hf hg
  rw [hx]
  change AdmissiblePotential.potential (P (n+m)) (Kn (n+m))
    (raw (f : (Fin n → X) → ℝ) (g : (Fin m → X) → ℝ)) x = _
  rw [potential_raw]
  simpa only [TupleAppendMeasure.split_apply] using
    congrArg₂ (fun a b : ℝ ↦ a*b) hf.symm hg.symm

variable (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "O" => FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover
local notation "J" => SobolevCompletion.realization (AdmissiblePotential.transform μ hK)
local notation "Phys" => FiniteCovarianceTensor.physical μ hK

/-- The original canonical tensor of a full product test is its actual completed append. -/
theorem ofTest_append (n m : ℕ) (f : AdmissibleTests.space (P n) (hKn n))
    (g : AdmissibleTests.space (P m) (hKn m)) :
    O (n+m) (test μ hK n m f g) = CompletedTensorAppend.append Base n m (O n f) (O m g) := by
  apply (Phys (n+m)).injective
  rw [FiniteCovarianceTensor.physical_ofTest]
  apply Lp.ext
  have hA := ScalarTensorAppend.realization_append_ae μ J n m (O n f) (O m g)
  change Phys (n+m) (CompletedTensorAppend.append Base n m (O n f) (O m g)) =ᵐ[P (n+m)]
    (fun x ↦ Phys n (O n f) (fun i ↦ x (i.castAdd m)) *
      Phys m (O m g) (fun j ↦ x (j.natAdd n))) at hA
  rw [FiniteCovarianceTensor.physical_ofTest,FiniteCovarianceTensor.physical_ofTest] at hA
  exact (transform_test_ae μ hK n m f g).trans hA.symm
end BCCK.FiniteCovarianceTestAppend
