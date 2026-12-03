module

public import BCCK.CovarianceTemporalTensor
public import BCCK.JointL2Sections
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Canonical signed-potential temporal realization and actual recovery

The original temporal tensor embeds isometrically into scalar L² on original
finite time and spatial product measures. Its image is the actual signed
product potential for full joint tests. The genuine Hilbert adjoint recovers
every original tensor on this image; no onto scalar-L² premise is imposed.
Strong measurability of full parameter families follows from actual joint
potentials on a separable original scalar measure, without ambient probability
space or source-Hilbert separability assumptions.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.CovarianceTemporalPhysical
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

def physical (n : ℕ) : HilbertPower (TemporalNoise.Space Base) n →ₗᵢ[ℝ]
    Lp ℝ 2 ((TM n).prod (PX n)) :=
  (HilbertFieldRealization.product (TM n) (PX n)
    (SobolevCompletion.realization
      (AdmissiblePotential.transform (PX n) (FiniteFactorKernel.measurable_kernel hK n)))).comp
    (CovarianceTemporalTensor.equivalence μ hK S hS hadmS hcover n).toLinearIsometry

theorem physical_ofEnergy (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hΦ : Measurable Φ)
    (hfin : AdmissibleJointFields.energy (TM n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) Φ < ∞) :
    physical μ hK S hS hadmS hcover n
      (CovarianceTemporalTensor.ofEnergy μ hK S hS hadmS hcover n Φ hΦ hfin) =
      (AdmissibleJointFields.memLp_physical (TM n) (PX n)
        (FiniteFactorKernel.measurable_kernel hK n) hΦ hfin).toLp
          (AdmissibleJointFields.physical (PX n)
            (K := FiniteFactorKernel.kernel (K := K) n) Φ) := by
  change HilbertFieldRealization.product (TM n) (PX n) _
    (CovarianceTemporalTensor.equivalence μ hK S hS hadmS hcover n _) = _
  rw [CovarianceTemporalTensor.equivalence_ofEnergy]
  exact AdmissibleJointFields.field_realization (TM n) (PX n)
    (FiniteFactorKernel.measurable_kernel hK n)
    (AdmissibleJointFields.memLp_physical (TM n) (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) hΦ hfin)
    (JointCovarianceEnergy.admissible_ae (PX n)
      (FiniteFactorKernel.measurable_kernel hK n) (TM n) hΦ hfin)

def recover (n : ℕ) : Lp ℝ 2 ((TM n).prod (PX n)) →L[ℝ]
    HilbertPower (TemporalNoise.Space Base) n :=
  (physical μ hK S hS hadmS hcover n).toContinuousLinearMap.adjoint

theorem recover_physical (n : ℕ) (f : HilbertPower (TemporalNoise.Space Base) n) :
    recover μ hK S hS hadmS hcover n (physical μ hK S hS hadmS hcover n f) = f := by
  have he := (ContinuousLinearMap.isometry_iff_adjoint_comp_self
    (physical μ hK S hS hadmS hcover n).toContinuousLinearMap).mp
      (physical μ hK S hS hadmS hcover n).isometry
  exact congrArg (fun L ↦ L f) he

theorem stronglyMeasurable_of_physical {A : Type*} [MeasurableSpace A]
    (n : ℕ) {U : A → HilbertPower (TemporalNoise.Space Base) n}
    (hU : StronglyMeasurable (fun a ↦ physical μ hK S hS hadmS hcover n (U a))) :
    StronglyMeasurable U := by
  have hm := (recover μ hK S hS hadmS hcover n).continuous.comp_stronglyMeasurable hU
  simpa only [recover_physical] using hm


section Parameters
variable {A : Type*} [MeasurableSpace A]

def parameterPhysical (n : ℕ) (Φ : A × ((Fin n → ℝ) × (Fin n → X)) → ℝ)
    (q : A × ((Fin n → ℝ) × (Fin n → X))) : ℝ :=
  AdmissibleJointFields.physical (PX n) (K := FiniteFactorKernel.kernel (K := K) n)
    (fun z ↦ Φ (q.1, z)) q.2

include hK in
theorem measurable_parameterPhysical (n : ℕ)
    {Φ : A × ((Fin n → ℝ) × (Fin n → X)) → ℝ} (hΦ : Measurable Φ) :
    Measurable (parameterPhysical μ (K := K) n Φ) := by
  have hinput : Measurable (fun q : (A × (Fin n → ℝ)) × (Fin n → X) ↦
      Φ (q.1.1, (q.1.2, q.2))) :=
    hΦ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hp := AdmissibleJointFields.measurable_physical (PX n)
    (FiniteFactorKernel.measurable_kernel hK n) hinput
  exact hp.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

def family (n : ℕ) (Φ : A × ((Fin n → ℝ) × (Fin n → X)) → ℝ) (hΦ : Measurable Φ)
    (hfin : ∀ a, AdmissibleJointFields.energy (TM n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) (fun q ↦ Φ (a, q)) < ∞)
    (a : A) : HilbertPower (TemporalNoise.Space Base) n :=
  CovarianceTemporalTensor.ofEnergy μ hK S hS hadmS hcover n
    (fun q ↦ Φ (a, q)) (hΦ.comp (measurable_const.prodMk measurable_id)) (hfin a)

theorem stronglyMeasurable_family (n : ℕ)
    [IsSeparable ((PositiveTimePiL2Equivalence.realMeasure n).prod
      (FiniteProductL2Tensor.tupleMeasure μ n))]
    (Φ : A × ((Fin n → ℝ) × (Fin n → X)) → ℝ) (hΦ : Measurable Φ)
    (hfin : ∀ a, AdmissibleJointFields.energy (TM n) (PX n)
      (K := FiniteFactorKernel.kernel (K := K) n) (fun q ↦ Φ (a, q)) < ∞) :
    StronglyMeasurable (family μ hK S hS hadmS hcover n Φ hΦ hfin) := by
  have hLp (a : A) : MemLp (fun q ↦ parameterPhysical μ (K := K) n Φ (a, q)) 2
      ((TM n).prod (PX n)) :=
    AdmissibleJointFields.memLp_physical (TM n) (PX n)
      (FiniteFactorKernel.measurable_kernel hK n)
      (hΦ.comp (measurable_const.prodMk measurable_id)) (hfin a)
  have hsm := JointL2Sections.stronglyMeasurable_section ((TM n).prod (PX n))
    (parameterPhysical μ (K := K) n Φ) (measurable_parameterPhysical μ hK n hΦ) hLp
  apply stronglyMeasurable_of_physical μ hK S hS hadmS hcover n
  convert hsm using 1
  funext a
  exact physical_ofEnergy μ hK S hS hadmS hcover n (fun q ↦ Φ (a, q))
    (hΦ.comp (measurable_const.prodMk measurable_id)) (hfin a)
end Parameters

end BCCK.CovarianceTemporalPhysical
