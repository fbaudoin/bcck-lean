module
public import BCCK.CovarianceTemporalAppend
public import BCCK.CovarianceTemporalShift
public import BCCK.TemporalWindowTensor
public import BCCK.WienerSupportedProduct
public import BCCK.AppendSymmetry

/-! # Actual original-noise products of full joint covariance tests on disjoint time blocks

Literal temporal support of a full finite-absolute-energy joint test gives a tensor in
its actual supported Hilbert power. Its original Wiener integral is then multiplied
using the proved independent-support product theorem. The block test is the literal
prefix/suffix product from `CovarianceTemporalAppend`; no product identity or supported
tensor representation is assumed. The strict-lag specialization derives the later
support directly from the raw cutoff. All degrees, including zero, use the same formula.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.CovarianceWienerBlock
open PAM.OrderedWienerTensor
/-- Support is realized inside the original supported symmetric tensor power. -/
private theorem supported_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : Set ℝ) (hA : MeasurableSet A) (n : ℕ)
    (u : HilbertPower (TemporalNoise.Space H) n)
    (hu : ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure n,
      t ∉ TemporalWindowTensor.window A n → TemporalTensorRealization.equivalence H n u t = 0) :
    ∃ v : SymmetricPower (TemporalNoise.supported (H := H) A) n,
      HilbertTensorTransport.symmetricMap
        (Submodule.subtypeₗᵢ (TemporalNoise.supported (H := H) A)) n v =
          HilbertSymmetrization.projection (TemporalNoise.Space H) n u := by
  obtain ⟨g,hg⟩ := TemporalWindowTensor.exists_supported H A hA n u hu
  refine ⟨HilbertSymmetrization.projection _ n g,?_⟩
  apply Subtype.ext
  change HilbertTensorTransport.completedMap _ n (average _ n g) =
    average (TemporalNoise.Space H) n u
  rw [HilbertTensorTransport.completedMap_average,hg]

/-- The auxiliary vector equality is the proved deterministic raw-test append identity. -/
private theorem product_of_supported {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    {Q : Measure Ω} [Q.IsComplete] (D : IsonormalData.Data H Ω Q) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (n m : ℕ) (u : HilbertPower (TemporalNoise.Space H) n)
    (v : HilbertPower (TemporalNoise.Space H) m)
    (w : HilbertPower (TemporalNoise.Space H) (n+m))
    (hw : w = CompletedTensorAppend.append (TemporalNoise.Space H) n m u v)
    (hu : ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure n,
      t ∉ TemporalWindowTensor.window A n → TemporalTensorRealization.equivalence H n u t = 0)
    (hv : ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure m,
      t ∉ TemporalWindowTensor.window B m → TemporalTensorRealization.equivalence H m v t = 0) :
    HilbertWienerTransport.integral D basis (n+m)
      (HilbertSymmetrization.projection (TemporalNoise.Space H) (n+m)
        w) =ᵐ[Q]
      fun ω ↦ HilbertWienerTransport.integral D basis n
        (HilbertSymmetrization.projection (TemporalNoise.Space H) n u) ω *
        HilbertWienerTransport.integral D basis m
          (HilbertSymmetrization.projection (TemporalNoise.Space H) m v) ω := by
  rw [hw]
  obtain ⟨su,hsu⟩ := supported_projection A hA n u hu
  obtain ⟨sv,hsv⟩ := supported_projection B hB m v hv
  have hp := WienerSupportedProduct.integral_ae D basis hA hB hd n m su sv
  rw [hsu,hsv] at hp
  have he : HilbertSymmetrization.projection (TemporalNoise.Space H) (n+m)
      (CompletedTensorAppend.append (TemporalNoise.Space H) n m
        (HilbertSymmetrization.projection (TemporalNoise.Space H) n u).val
        (HilbertSymmetrization.projection (TemporalNoise.Space H) m v).val) =
      HilbertSymmetrization.projection (TemporalNoise.Space H) (n+m)
        (CompletedTensorAppend.append (TemporalNoise.Space H) n m u v) :=
    AppendSymmetry.projection_append (TemporalNoise.Space H) n m u v
  rw [he] at hp
  exact hp

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set X) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible μ K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ x, ∀ᶠ k in atTop, x ∈ S k)
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)
local notation "T" => TemporalNoise.Space Base
local notation "V" => CovarianceTemporalTests.vector μ hK S hS hadmS hcover
local notation "G" => TemporalTensorRealization.equivalence Base
local notation "P" => FiniteProductL2Tensor.tupleMeasure μ
local notation "hKn" => FiniteFactorKernel.measurable_kernel hK

/-- A literal raw temporal cutoff gives genuine a.e. support of the existing vector. -/
theorem vector_support (A : Set ℝ) (n : ℕ) (f : CovarianceTemporalTests.TestSpace μ hK n)
    (hf : ∀ t, t ∉ TemporalWindowTensor.window A n → ∀ x,
      (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x) = 0) :
    ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure n,
      t ∉ TemporalWindowTensor.window A n → G n (V n f) t = 0 := by
  filter_upwards [CovarianceTemporalTests.temporal_sections μ hK S hS hadmS hcover n f]
    with t ht hnot
  obtain ⟨hadm,he⟩ := ht
  rw [he]
  have hz : (⟨fun x ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x),hadm⟩ :
      AdmissibleTests.space (P n) (hKn n)) = 0 := by
    apply Subtype.ext
    funext x
    exact hf t hnot x
  rw [hz]
  simp only [FiniteCovarianceTensor.ofTest,map_zero]

/-- The actual symmetric coefficient comes from the original supported temporal subspace. -/
theorem exists_symmetric (A : Set ℝ) (hA : MeasurableSet A) (n : ℕ)
    (f : CovarianceTemporalTests.TestSpace μ hK n)
    (hf : ∀ t, t ∉ TemporalWindowTensor.window A n → ∀ x,
      (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x) = 0) :
    ∃ u : SymmetricPower (TemporalNoise.supported (H := Base) A) n,
      HilbertTensorTransport.symmetricMap
        (Submodule.subtypeₗᵢ (TemporalNoise.supported (H := Base) A)) n u =
          HilbertSymmetrization.projection T n (V n f) := by
  exact supported_projection A hA n (V n f)
    (vector_support μ hK S hS hadmS hcover A n f hf)

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data
    (SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK)) Ω Q)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hK))))
local notation "I" => HilbertWienerTransport.integral D basis

include S hS hadmS hcover D basis in
/-- Exact original sample product for arbitrary full tests on disjoint raw time windows. -/
theorem integral_ae (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hd : Disjoint A B) (n m : ℕ)
    (f : CovarianceTemporalTests.TestSpace μ hK n) (g : CovarianceTemporalTests.TestSpace μ hK m)
    (hf : ∀ t, t ∉ TemporalWindowTensor.window A n → ∀ x,
      (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x) = 0)
    (hg : ∀ t, t ∉ TemporalWindowTensor.window B m → ∀ x,
      (g : (Fin m → ℝ) × (Fin m → X) → ℝ) (t,x) = 0) :
    I (n+m) (HilbertSymmetrization.projection T (n+m)
      (V (n+m) (CovarianceTemporalAppend.test μ hK n m f g))) =ᵐ[Q]
      fun ω ↦ I n (HilbertSymmetrization.projection T n (V n f)) ω *
        I m (HilbertSymmetrization.projection T m (V m g)) ω := by
  exact product_of_supported (H := Base) D basis A B hA hB hd n m (V n f) (V m g)
    (V (n+m) (CovarianceTemporalAppend.test μ hK n m f g))
    (CovarianceTemporalAppend.vector_test μ hK S hS hadmS hcover n m f g)
    (vector_support μ hK S hS hadmS hcover A n f hf)
    (vector_support μ hK S hS hadmS hcover B m g hg)

omit S hS hadmS hcover D basis in
/-- Strict lag already makes the later raw test vanish outside its actual later window. -/
theorem shifted_raw_support (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (f : CovarianceTemporalTests.TestSpace μ hK n) (t : Fin n → ℝ)
    (ht : t ∉ TemporalWindowTensor.window (Ioi a) n) (x : Fin n → X) :
    (CovarianceTemporalShift.test μ hK a ha n f : (Fin n → ℝ) × (Fin n → X) → ℝ)
      (t,x) = 0 := by
  change (TemporalTupleShift.window a n).indicator
    (fun s ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
      (TemporalTupleShift.lag a n s,x)) t = 0
  exact indicator_of_notMem ht _

include S hS hadmS hcover D basis in
/-- An earlier test and any strictly shifted full test have the exact Wiener block product. -/
theorem shifted_integral_ae (a : ℝ) (ha : 0 ≤ a) (n m : ℕ)
    (f : CovarianceTemporalTests.TestSpace μ hK n) (g : CovarianceTemporalTests.TestSpace μ hK m)
    (hf : ∀ t, t ∉ TemporalWindowTensor.window (Iio a) n → ∀ x,
      (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (t,x) = 0) :
    I (n+m) (HilbertSymmetrization.projection T (n+m)
      (V (n+m) (CovarianceTemporalAppend.test μ hK n m f
        (CovarianceTemporalShift.test μ hK a ha m g)))) =ᵐ[Q]
      fun ω ↦ I n (HilbertSymmetrization.projection T n (V n f)) ω *
        I m (HilbertSymmetrization.projection T m
          (V m (CovarianceTemporalShift.test μ hK a ha m g))) ω := by
  exact integral_ae μ hK S hS hadmS hcover D basis (Iio a) (Ioi a)
    measurableSet_Iio measurableSet_Ioi (disjoint_left.mpr (fun _ hx hy ↦ lt_asymm hx hy))
    n m f (CovarianceTemporalShift.test μ hK a ha m g) hf
    (shifted_raw_support μ hK a ha m g)
end BCCK.CovarianceWienerBlock
