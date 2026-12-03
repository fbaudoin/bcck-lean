module
public import BCCK.CovarianceTemporalTests
public import BCCK.TemporalTupleShift

/-! # Exact all-slot shifts of original finite absolute-covariance joint tests

The raw test is extended by zero outside the strict shifted time window. Its genuine
integrated absolute covariance energy is unchanged. The represented vector is the
slotwise shift on the existing covariance-null Hilbert completion. This is the full
`CovarianceTemporalTests.TestSpace`, not a characterization of the weaker stochastic
signed-potential integration domain. No pointwise covariance bound is used.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.CovarianceTemporalShift
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "M" => PositiveTimePiL2Equivalence.realMeasure
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "Kn" => FiniteFactorKernel.kernel (K := K)
local notation "hKn" => FiniteFactorKernel.measurable_kernel hK

/-- Literal common lag, with strict cutoff in every original time coordinate. -/
def raw (a : ℝ) (n : ℕ) (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (q : (Fin n → ℝ) × (Fin n → X)) : ℝ := by
  classical
  exact (TemporalTupleShift.window a n).indicator
    (fun t ↦ f (TemporalTupleShift.lag a n t,q.2)) q.1

/-- Joint measurability survives the actual finite-coordinate cutoff and lag. -/
theorem measurable_raw (a : ℝ) (n : ℕ) {f : (Fin n → ℝ) × (Fin n → X) → ℝ}
    (hf : Measurable f) : Measurable (raw a n f) := by
  have he : raw a n f = ((Prod.fst ⁻¹' TemporalTupleShift.window a n) :
      Set ((Fin n → ℝ) × (Fin n → X))).indicator
        (fun q ↦ f (TemporalTupleShift.lag a n q.1,q.2)) := by
    funext q
    by_cases hq : q.1 ∈ TemporalTupleShift.window a n <;> simp [raw,hq]
  rw [he]
  apply Measurable.indicator _
    ((TemporalTupleShift.measurableSet_window a n).preimage measurable_fst)
  apply hf.comp
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).sub measurable_const

include hK in
/-- Exact extended-valued energy transport, without requiring its finiteness. -/
theorem energy_raw (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    {f : (Fin n → ℝ) × (Fin n → X) → ℝ} (hf : Measurable f) :
    AdmissibleJointFields.energy (M n) (P n) (K := Kn n) (raw a n f) =
      AdmissibleJointFields.energy (M n) (P n) (K := Kn n) f := by
  unfold AdmissibleJointFields.energy
  have he (t : Fin n → ℝ) : AdmissibleTests.energy (P n) (Kn n)
      (fun x ↦ raw a n f (t,x)) =
      (TemporalTupleShift.window a n).indicator
        (fun t ↦ AdmissibleTests.energy (P n) (Kn n)
          (fun x ↦ f (TemporalTupleShift.lag a n t,x))) t := by
    classical
    by_cases ht : t ∈ TemporalTupleShift.window a n
    · simp [raw,ht]
    · simp only [raw,indicator_of_notMem ht]
      exact AdmissibleTests.energy_zero (P n) (K := Kn n)
  simp_rw [he]
  rw [lintegral_indicator (TemporalTupleShift.measurableSet_window a n)]
  exact (TemporalTupleShift.preserving a ha n).lintegral_comp
    (JointCovarianceEnergy.measurable_section_energy (P n) (hKn n) hf)

/-- The shifted raw function belongs to the same full finite-energy joint test class. -/
def test (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (f : CovarianceTemporalTests.TestSpace μ hK n) :
    CovarianceTemporalTests.TestSpace μ hK n :=
  ⟨raw a n f,measurable_raw a n f.property.1,by
    rw [energy_raw μ hK a ha n f.property.1]
    exact f.property.2⟩

variable (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "G" => TemporalTensorRealization.equivalence Base
local notation "V" => CovarianceTemporalTests.vector μ hK S hS hadmS hcover
local notation "O" => FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover

/-- The actual test vector is transported by the original completed temporal shift. -/
theorem vector_test (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (f : CovarianceTemporalTests.TestSpace μ hK n) :
    V n (test μ hK a ha n f) = HilbertTensorTransport.completedMap
      (TemporalExtension.shift (H := Base) a ha) n (V n f) := by
  apply (G n).injective
  apply Lp.ext
  have hp := (ae_restrict_iff' (TemporalTupleShift.measurableSet_window a n)).mp
    ((TemporalTupleShift.preserving a ha n).quasiMeasurePreserving.ae
      (CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n f))
  filter_upwards [hp,CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n
    (test μ hK a ha n f),TemporalTupleShift.tensor_ae a ha n (V n f)] with t hsrc hnew ht
  obtain ⟨hnew,henew⟩ := hnew
  rw [henew,ht]
  by_cases hw : t ∈ TemporalTupleShift.window a n
  · rw [indicator_of_mem hw]
    obtain ⟨hold,heold⟩ := hsrc hw
    rw [heold]
    apply congrArg (O n)
    apply Subtype.ext
    funext x
    change raw a n f (t,x) = (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
      (TemporalTupleShift.lag a n t,x)
    exact indicator_of_mem hw _
  · rw [indicator_of_notMem hw]
    have hz : (⟨fun x ↦ (test μ hK a ha n f :
        (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x),hnew⟩ :
          AdmissibleTests.space (P n) (hKn n)) = 0 := by
      apply Subtype.ext
      funext x
      change raw a n f (t,x) = 0
      exact indicator_of_notMem hw _
    rw [hz]
    simp only [FiniteCovarianceTensor.ofTest,map_zero]
end BCCK.CovarianceTemporalShift
