module
public import BCCK.FundamentalColoredJoint
public import BCCK.CovarianceTemporalZero
public import BCCK.SourceWienerCentering

/-! # The original nonzero-time colored endpoint mean -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct Topology
noncomputable section
namespace BCCK.FundamentalColoredMean
open PAM.OrderedWienerTensor PAM.OrderedWienerFull FundamentalWhiteJoint
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))


local notation "hU" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "S" => RieszSobolev.Sobolev μ γ p heat.measurable
local notation "H" => TemporalNoise.Space S
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "RK" => RieszKernel.kernel γ p
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hU heat.symmetric heat.chapman γ hγ h2γr
local notation "Test" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "I" => FundamentalColoredWiener.term μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "V" => FundamentalColoredSum.value μ p heat β r dw c C hc hC γ hγ h2γr hD hu D basis
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ


local notation "K" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC.le hD hU
local notation "Avg" => CovarianceTemporalTests.averageTest μ hRK

omit [BorelSpace X] [SecondCountableTopology X] in
theorem kernel_zero (T : ℝ) (hT : 0 < T) (x y : X) :
    K 0 T hT x y = scalarKernel H (p T x y) := by
  apply Subtype.ext
  rw [FundamentalColoredTensor.kernel_val]
  let f := Avg 0 (Test 0 T hT x y)
  have hc (q : (Fin 0 → ℝ) × (Fin 0 → X)) :
      (f : (Fin 0 → ℝ) × (Fin 0 → X) → ℝ) q = p T x y := by
    rcases q with ⟨a,b⟩
    change (Avg 0 (Test 0 T hT x y) : (Fin 0 → ℝ) × (Fin 0 → X) → ℝ) (a,b) = _
    rw [CovarianceTemporalTests.averageTest_apply]
    have h (e : Equiv.Perm (Fin 0)) :
        FiniteJointCovariance.slotPermute e (Test 0 T hT x y) (a,b) = p T x y := rfl
    simp [FiniteJointCovariance.scalarAverage,Pi.smul_apply,h]
  exact CovarianceTemporalZero.vector_eq_scalar μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) f (p T x y) hc

omit [BorelSpace X] [SecondCountableTopology X] in
include hdw hl in
theorem mean_value (T : ℝ) (hT : 0 < T) (x y : X) :
    (∫ ω, V T hT x y ω ∂P) = p T x y := by
  have h := FundamentalColoredSum.hasSum_value μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis T hT x y
  have hg := SourceWienerCentering.coefficient_eq_expectation D basis (fun n ↦ K n T hT x y)
    (V T hT x y) h
  change SourceWienerCentering.coefficient (K 0 T hT x y) =
    (∫ ω, V T hT x y ω ∂P) at hg
  rw [kernel_zero μ p heat β r dw c C hc hC γ hγ h2γr hD hu T hT x y] at hg
  exact hg.symm.trans (PAM.OrderedWienerFull.scalar_coe _ _)

include hdw hl in
theorem mean_field (a : Parameter X) :
    (∫ ω, FundamentalColoredJoint.field μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis (a,ω) ∂P) = p a.val.1 a.val.2.1 a.val.2.2 :=
  (integral_congr_ae (FundamentalColoredJoint.field_ae μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu D basis a)).trans (mean_value μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu D basis a.val.1 a.property a.val.2.1 a.val.2.2)

end BCCK.FundamentalColoredMean
