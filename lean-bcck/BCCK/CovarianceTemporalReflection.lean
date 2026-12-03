module
public import BCCK.TemporalTupleReflection
public import BCCK.CovarianceTemporalTests

/-! # Literal temporal reflection of actual joint covariance tests -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
namespace BCCK.CovarianceTemporalReflection
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in Filter.atTop, x ∈ S k)
local notation "B" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "hFK" => FiniteFactorKernel.measurable_kernel hK
local notation "F" => TemporalTensorRealization.equivalence B
local notation "V" => CovarianceTemporalTests.vector μ hK S hS hadmS hcover
local notation "Sx" => FiniteCovarianceTensor.ofTest μ hK S hS hadmS hcover
local notation "A" => fun n ↦ AdmissibleTests.space (PX n) (hFK n)

/-- Two admissible tests agreeing by temporal reflection yield the actual tensor transport. -/
theorem vector (s t : ℝ) (hs : 0 ≤ s) (n : ℕ)
    (f g : CovarianceTemporalTests.TestSpace μ hK n)
    (h : ∀ a x, (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (TemporalTupleReflection.tuple s t n a,x) = (g : (Fin n → ℝ) × (Fin n → X) → ℝ) (a,x)) :
    HilbertTensorTransport.completedMap (TemporalReflection.isometry (H := B) s t hs) n (V n f)
      = V n g := by
  apply (F n).injective
  rw [TemporalTupleReflection.tensor]
  have hp := TemporalTupleReflection.preserving s t hs n
  have hu := hp.quasiMeasurePreserving.ae
    (CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n f)
  have hv := CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n g
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (F n (V n f)) hp,hu,hv] with a hC hu hv
  obtain ⟨hf,hu⟩ := hu
  obtain ⟨hg,hv⟩ := hv
  have he : (⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (TemporalTupleReflection.tuple s t n a,x),hf⟩ : A n) =
      ⟨fun x ↦ (g : (Fin n → ℝ) × (Fin n → X) → ℝ) (a,x),hg⟩ := Subtype.ext (funext (h a))
  exact hC.trans (hu.trans ((congrArg (Sx n) he).trans hv.symm))

end BCCK.CovarianceTemporalReflection
