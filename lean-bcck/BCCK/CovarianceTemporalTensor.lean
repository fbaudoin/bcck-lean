module

public import BCCK.TemporalTensorRealization
public import BCCK.FiniteCovarianceTensor
public import BCCK.JointCovarianceEnergy
public import BCCK.HilbertLpTransport

/-! # Genuine original temporal tensors from full joint covariance tests

The actual finite spatial full-test completion and real temporal tensor
realization give an onto correspondence. Finite integrated absolute energy
constructs the original temporal tensor, with exact test sections and covariance
norm. This sufficient deterministic constructor does not narrow stochastic classes.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.CovarianceTemporalTensor
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)

local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "RT" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

def equivalence (n : ℕ) : HilbertPower (TemporalNoise.Space Base) n ≃ₗᵢ[ℝ]
    Lp (FiniteCovarianceTensor.Space μ hK n) 2 (RT n) :=
  (TemporalTensorRealization.equivalence Base n).trans
    (HilbertLpTransport.equivalence (RT n)
      (FiniteCovarianceTensor.equivalence μ hK S hS hadmS hcover n))

def ofEnergy (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy (RT n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) Φ < ∞) :
    HilbertPower (TemporalNoise.Space Base) n :=
  (equivalence μ hK S hS hadmS hcover n).symm
    (AdmissibleJointFields.fieldOfEnergy (RT n) (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) Φ hΦ hfin)

theorem equivalence_ofEnergy (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy (RT n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) Φ < ∞) :
    equivalence μ hK S hS hadmS hcover n
      (ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin) =
      AdmissibleJointFields.fieldOfEnergy (RT n) (PX n)
        (FiniteFactorKernel.measurable_kernel hK n) Φ hΦ hfin :=
  (equivalence μ hK S hS hadmS hcover n).apply_symm_apply _


theorem ofEnergy_sections (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy (RT n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) Φ < ∞) :
    ∀ᵐ a ∂RT n, ∃ ha : AdmissibleTests.Admissible (PX n)
      (FiniteFactorKernel.kernel (K := K) n) (fun x ↦ Φ (a, x)),
      equivalence μ hK S hS hadmS hcover n
        (ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin) a =
        SobolevCompletion.embed
          (AdmissiblePotential.transform (PX n) (FiniteFactorKernel.measurable_kernel hK n))
          ⟨fun x ↦ Φ (a, x), ha⟩ := by
  rw [equivalence_ofEnergy]
  exact AdmissibleJointFields.field_sections (RT n) (PX n)
    (FiniteFactorKernel.measurable_kernel hK n)
    (AdmissibleJointFields.memLp_physical (RT n) (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) hΦ hfin)
    (JointCovarianceEnergy.admissible_ae (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) (RT n) hΦ hfin)

theorem norm_ofEnergy_sq (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy (RT n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) Φ < ∞) :
    ‖ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin‖ ^ 2 =
      ∫ a, ∫ y, ∫ z, Φ (a, y) * Φ (a, z) *
        (AdmissibleTests.covariance (PX n)
          (FiniteFactorKernel.kernel (K := K) n) y z).toReal ∂PX n ∂PX n ∂RT n := by
  have hn := (equivalence μ hK S hS hadmS hcover n).norm_map
    (ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin)
  rw [equivalence_ofEnergy] at hn
  rw [← hn, ← real_inner_self_eq_norm_sq]
  exact AdmissibleJointFields.inner_fields (RT n) (PX n)
    (FiniteFactorKernel.measurable_kernel hK n)
    (AdmissibleJointFields.memLp_physical (RT n) (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) hΦ hfin)
    (AdmissibleJointFields.memLp_physical (RT n) (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) hΦ hfin)
    (JointCovarianceEnergy.admissible_ae (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) (RT n) hΦ hfin)
    (JointCovarianceEnergy.admissible_ae (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) (RT n) hΦ hfin)

end BCCK.CovarianceTemporalTensor
