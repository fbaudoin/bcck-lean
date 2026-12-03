module

public import BCCK.FiniteCovarianceTensor
public import BCCK.FiniteJointCovariance

/-! # Original full covariance-test coordinate permutations

Literal product factor symmetries preserve every original full test. Its
actual signed transform commutes with original measure-preserving coordinate
pullback. Canonical factorwise J and completed tensor permutation laws then
identify the original covariance-null class of every permuted full test. No
onto scalar-L² premise or point-evaluation vector is imposed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FiniteCovariancePermutation
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := K)
local notation "hFK" => FiniteFactorKernel.measurable_kernel hK

def testPermutation {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : AdmissibleTests.space (PX n) (hFK n)) : AdmissibleTests.space (PX n) (hFK n) :=
  ⟨fun x : Fin n → X ↦ (f : (Fin n → X) → ℝ)
    (FiniteProductL2Tensor.coordinatePermutation p x),
    ⟨f.property.1.comp (FiniteProductL2Tensor.coordinatePermutation p).measurable, by
      rw [JointCovarianceTests.energy_transport (PX n) (hFK n)
        (FiniteProductL2Tensor.coordinatePermutation p)
        (FiniteProductL2Tensor.measurePreserving_permutation μ p)
        (FiniteJointCovariance.kernel_permutation n p) f.property.1]
      exact f.property.2⟩⟩

theorem potential_permutation {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : (Fin n → X) → ℝ) (x : Fin n → X) :
    AdmissiblePotential.potential (PX n) (FK n)
      (fun y ↦ f (FiniteProductL2Tensor.coordinatePermutation p y)) x =
      AdmissiblePotential.potential (PX n) (FK n) f
        (FiniteProductL2Tensor.coordinatePermutation p x) := by
  have he := (FiniteProductL2Tensor.measurePreserving_permutation μ p).integral_comp'
    (fun y ↦ (FK n (FiniteProductL2Tensor.coordinatePermutation p x) y).toReal * f y)
  simpa only [AdmissiblePotential.potential, FiniteJointCovariance.kernel_permutation] using he

theorem transform_permutation {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : AdmissibleTests.space (PX n) (hFK n)) :
    AdmissiblePotential.transform (PX n) (hFK n) (testPermutation μ hK p f) =
      FiniteProductL2Tensor.permutation μ p (AdmissiblePotential.transform (PX n) (hFK n) f) := by
  apply Lp.ext
  have he := (FiniteProductL2Tensor.measurePreserving_permutation μ p).quasiMeasurePreserving
    |>.ae_eq_comp (AdmissiblePotential.transform_ae_eq (PX n) (hFK n) f)
  have hp : FiniteProductL2Tensor.permutation μ p
      (AdmissiblePotential.transform (PX n) (hFK n) f) =ᵐ[PX n]
        (fun x ↦ AdmissiblePotential.transform (PX n) (hFK n) f
          (FiniteProductL2Tensor.coordinatePermutation p x)) :=
    Lp.coeFn_compMeasurePreserving (AdmissiblePotential.transform (PX n) (hFK n) f)
      (FiniteProductL2Tensor.measurePreserving_permutation μ p)
  filter_upwards [AdmissiblePotential.transform_ae_eq (PX n) (hFK n) (testPermutation μ hK p f),
    hp, he] with x hx hp he
  simp only [Function.comp_apply] at he
  rw [hx, hp, he]
  exact potential_permutation μ p f x

theorem physical_permute {n : ℕ} (p : Equiv.Perm (Fin n)) (f : HilbertPower Base n) :
    FiniteCovarianceTensor.physical μ hK n (permute Base p f) =
      FiniteProductL2Tensor.permutation μ p (FiniteCovarianceTensor.physical μ hK n f) := by
  change FiniteProductL2Tensor.equivalence μ n
    (HilbertTensorTransport.completedMap _ n (permute Base p f)) = _
  rw [HilbertTensorTransport.completedMap_permute]
  exact FiniteProductL2Tensor.equivalence_permute μ p _

variable (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)

theorem equivalence_permute_test {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : AdmissibleTests.space (PX n) (hFK n)) :
    FiniteCovarianceTensor.equivalence μ hK S hS hadmS hcover n
      (permute Base p (FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover n f)) =
      SobolevCompletion.embed (AdmissiblePotential.transform (PX n) (hFK n))
        (testPermutation μ hK p f) := by
  apply (SobolevCompletion.realization (AdmissiblePotential.transform (PX n) (hFK n))).injective
  rw [FiniteCovarianceTensor.realization_equivalence, SobolevCompletion.realization_embed,
    physical_permute, FiniteCovarianceTensor.physical_ofTest]
  exact (transform_permutation μ hK p f).symm

end BCCK.FiniteCovariancePermutation
