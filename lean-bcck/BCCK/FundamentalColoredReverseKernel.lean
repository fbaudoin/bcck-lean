module
public import BCCK.CovarianceTemporalReflection
public import BCCK.FundamentalColoredJoint
public import BCCK.FundamentalWhiteReverseKernel

/-! # The original colored symmetric endpoint kernel is transposed by time reflection -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalColoredReverseKernel
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (p : ℝ → X → X → ℝ) (β T : ℝ)

omit [MeasurableSpace X] in
private theorem raw_apply (n : ℕ) (x y : X) (a : Fin n → ℝ) (z : Fin n → X) :
    FundamentalColoredTensor.raw p β n T x y (a,z) =
      FundamentalKernel.ordered p β T x y (fun i ↦ (a i,z i)) :=
  (FundamentalKernel.ordered_eq_chain p β y n T x (fun i ↦ (a i,z i))).symm

omit [MeasurableSpace X] in
/-- The original spatial variables are untouched by temporal reflection. -/
theorem scalar_average (hsym : ∀ u x y, p u x y = p u y x) (n : ℕ) (x y : X)
    (a : Fin n → ℝ) (z : Fin n → X) :
    FiniteJointCovariance.scalarAverage n (FundamentalColoredTensor.raw p β n T x y)
      (TemporalTupleReflection.tuple 0 T n a,z) =
    FiniteJointCovariance.scalarAverage n (FundamentalColoredTensor.raw p β n T y x) (a,z) := by
  classical
  have he (u v : X) (d : Fin n → ℝ) (w : Fin n → X) :
      FiniteJointCovariance.scalarAverage n (FundamentalColoredTensor.raw p β n T u v) (d,w) =
        WhiteTensorAveraging.scalarAverage n (FundamentalKernel.ordered p β T u v)
          (fun i ↦ (d i,w i)) := by
    simp only [FiniteJointCovariance.scalarAverage, WhiteTensorAveraging.scalarAverage,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, FiniteJointCovariance.slotPermute, raw_apply]
    rfl
  rw [he,he]
  exact FundamentalWhiteReverseKernel.average_tuple p hsym β T n x y (fun i ↦ (a i,z i))

variable (μ : Measure X) [SigmaFinite μ] (heat : SourceHeatKernelProperties.Properties μ p)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "B" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "RK" => RieszKernel.measurable γ p heat.measurable
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hU heat.symmetric heat.chapman γ hγ h2γr
local notation "G" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC hD hU
local notation "A" => fun n T hT x y ↦ CovarianceTemporalTests.averageTest μ RK n
  (FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman γ r C hγ h2γr hC hD hU n T hT x y)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reflection transports the original singular covariance tensor to the swapped endpoint tensor. -/
theorem reflect_kernel (n : ℕ) (hT : 0 < T) (x y : X) :
    HilbertTensorTransport.symmetricMap (TemporalReflection.isometry (H := B) 0 T le_rfl) n
      (G n T hT x y) = G n T hT y x := by
  apply Subtype.ext
  change HilbertTensorTransport.completedMap (TemporalReflection.isometry (H := B) 0 T le_rfl) n
    (G n T hT x y).val = (G n T hT y x).val
  have hx := FundamentalColoredTensor.kernel_val μ p β heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman γ r C hγ h2γr hC hD hU n T hT x y
  have hy := FundamentalColoredTensor.kernel_val μ p β heat.measurable heat.nonneg heat.mass
    heat.symmetric heat.chapman γ r C hγ h2γr hC hD hU n T hT y x
  have hf : ∀ a z,
      (A n T hT x y : (Fin n → ℝ) × (Fin n → X) → ℝ)
        (TemporalTupleReflection.tuple 0 T n a,z) =
      (A n T hT y x : (Fin n → ℝ) × (Fin n → X) → ℝ) (a,z) := by
    intro a z
    rw [CovarianceTemporalTests.averageTest_apply, CovarianceTemporalTests.averageTest_apply]
    exact scalar_average p β T heat.symmetric n x y a z
  have he := CovarianceTemporalReflection.vector μ RK (spanningSets μ) (measurableSet_spanningSets μ)
    Cut (RieszProductCutoffs.eventually_mem_cutoff μ) 0 T le_rfl n (A n T hT x y) (A n T hT y x) hf
  exact (congrArg (HilbertTensorTransport.completedMap
    (TemporalReflection.isometry (H := B) 0 T le_rfl) n) hx).trans (he.trans hy.symm)

end BCCK.FundamentalColoredReverseKernel
