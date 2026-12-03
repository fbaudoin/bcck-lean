module
public import BCCK.CovarianceTemporalTests
public import PAM.OrderedWienerScalarCompatibility

/-! # The actual zero-fold scalar of the full covariance temporal tensor -/

@[expose] public section
open MeasureTheory Filter Set UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.CovarianceTemporalZero
open PAM.OrderedWienerTensor PAM.OrderedWienerFull

universe u
variable {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in atTop, x ∈ S k)

local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "T" => TemporalNoise.Space Base
local notation "ν" => PositiveTimePiL2Equivalence.realMeasure 0
local notation "π" => FiniteProductL2Tensor.tupleMeasure μ 0
local notation "h0" => FiniteFactorKernel.measurable_kernel hK 0
local notation "E" => CovarianceTemporalTensor.equivalence μ hK S hS hadmS hcover 0

theorem time_scalar_ae (c : ℝ) :
    TemporalTensorRealization.equivalence Base 0 (embedScalar T c) =ᵐ[ν]
      fun _ ↦ embedScalar Base c := by
  let e := TemporalTensorRealization.equivalence Base 0
  have h := TemporalTensorRealization.equivalence_pure_ae Base 0
    (fun i : Fin 0 ↦ Fin.elim0 i)
  change e (embedScalar T 1) =ᵐ[ν] (fun _ ↦ embedScalar Base 1) at h
  have hh (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
      embedScalar V c = c • embedScalar V 1 := by
    let i : Power V 0 →ₗᵢ[ℝ] HilbertPower V 0 := Completion.toComplₗᵢ
    have he : (ULift.up c : Power V 0) = c • (ULift.up 1 : Power V 0) := by
      change ULift.up c = ULift.up (c*1)
      rw [mul_one]
    exact (congrArg i he).trans (i.map_smul c _)
  change e (embedScalar T c) =ᵐ[ν] _
  rw [hh (↥T), map_smul]
  filter_upwards [h,Lp.coeFn_smul c (e (embedScalar T 1))] with a ha hb
  rw [hb,Pi.smul_apply,ha,← hh Base]

theorem scalar_image_ae (c : ℝ) :
    E (embedScalar T c) =ᵐ[ν] fun _ ↦
      SobolevCompletion.embed (AdmissiblePotential.transform π h0)
        ⟨fun _ ↦ c, FiniteCovarianceTensor.Scalar.admissible_all π Fin.elim0 (fun _ ↦ c)⟩ := by
  have h := HilbertLpTransport.equivalence_ae ν
    (FiniteCovarianceTensor.equivalence μ hK S hS hadmS hcover 0)
    (TemporalTensorRealization.equivalence Base 0 (embedScalar T c))
  have hc := time_scalar_ae μ hK c
  filter_upwards [h,hc] with a ha hca
  change E (embedScalar T c) a = _ at ha
  rw [ha,hca]
  exact FiniteCovarianceTensor.zero_scalar μ hK c

theorem vector_eq_scalar (f : CovarianceTemporalTests.TestSpace μ hK 0) (c : ℝ)
    (hf : ∀ q, (f : (Fin 0 → ℝ) × (Fin 0 → X) → ℝ) q = c) :
    CovarianceTemporalTests.vector μ hK S hS hadmS hcover 0 f = embedScalar T c := by
  apply (E).injective
  apply Lp.ext
  filter_upwards [CovarianceTemporalTests.vector_sections μ hK S hS hadmS hcover 0 f,
    scalar_image_ae μ hK S hS hadmS hcover c] with a ha hb
  obtain ⟨ht,ha⟩ := ha
  rw [ha,hb]
  apply congrArg (SobolevCompletion.embed (AdmissiblePotential.transform π h0))
  apply Subtype.ext
  funext w
  exact hf (a,w)

end BCCK.CovarianceTemporalZero
