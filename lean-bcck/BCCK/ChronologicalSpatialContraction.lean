module

public import BCCK.GivenRowRectangles
public import BCCK.ChronologicalRectangleDensity
public import BCCK.TemporalContractionLift
public import BCCK.TensorContractionPower

/-! # Deterministic spatial transport through original chronological tensors -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ChronologicalSpatialContraction
open PAM.OrderedWienerTensor

theorem map_indicator {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure A) (S : E →L[ℝ] F) {I : Set A} (hI : MeasurableSet I)
    (hfin : ν I ≠ ∞) (v : E) :
    S.compLpL 2 ν (indicatorConstLp 2 hI hfin v) =
      indicatorConstLp 2 hI hfin (S v) := by
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL S (indicatorConstLp 2 hI hfin v),
    (indicatorConstLp_coeFn : (indicatorConstLp 2 hI hfin v : A → E) =ᵐ[ν] I.indicator (fun _ ↦ v)),
    (indicatorConstLp_coeFn : (indicatorConstLp 2 hI hfin (S v) : A → F) =ᵐ[ν]
      I.indicator (fun _ ↦ S v))] with a h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases ha : a ∈ I <;> simp [ha]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (S : H →L[ℝ] H) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "T" => TemporalNoise.Space H
local notation "Q" => PAM.OrderedWienerCompletion.Rectangle H
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "M" => TensorContractionPower.operator (TemporalContractionLift.operator S)
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "V" => GivenChronologicalRows.Value D basis

/-- Apply the spatial operator to the sites while preserving the same time intervals. -/
def rectangle (r : Q) : Q := { r with site := fun j ↦ S (r.site j) }

omit [CompleteSpace H] in
/-- Temporal lifting carries each original cutoff interval to the same interval. -/
theorem interval (a b : ℝ≥0) (v : H) :
    TemporalContractionLift.operator S (ElementaryTemporalIntegral.interval a b v) =
      ElementaryTemporalIntegral.interval a b (S v) :=
  map_indicator TemporalNoise.timeMeasure S _ _ v

omit [CompleteSpace H] in
/-- The full tensor contraction preserves each chronological rectangle exactly. -/
theorem rectangle_tensor (n : ℕ) (r : Q) :
    M n (GivenChronologicalCreation.rectangle n r) =
      GivenChronologicalCreation.rectangle n (rectangle S r) := by
  simp only [GivenChronologicalCreation.rectangle, TensorContractionPower.operator_pure, interval,
    rectangle]

/-- The contraction preserves the original closed chronological kernel space. -/
theorem mapsTo_kernel (n : ℕ) : MapsTo (M n) (K n : Set (HilbertPower T n)) (K n) := by
  have hK : IsClosed (K n : Set (HilbertPower T n)) := by
    change IsClosed (range (GivenChronologicalCreation.tensor D basis n))
    rw [GivenChronologicalCreation.range_tensor]
    exact isClosed_closure
  have hKr : (K n : Set (HilbertPower T n)) =
      closure (range (GivenChronologicalCreation.raw (H := H) n)) :=
    GivenChronologicalCreation.range_tensor D basis n
  intro h hh
  apply closure_minimal (s := range (GivenChronologicalCreation.raw (H := H) n))
    (t := (M n) ⁻¹' (K n : Set (HilbertPower T n))) ?_
    (hK.preimage (M n).continuous) (hKr ▸ hh)
  rintro _ ⟨c, rfl⟩
  change M n (GivenChronologicalCreation.raw n c) ∈ K n
  classical
  simp only [GivenChronologicalCreation.raw, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul]
  apply Submodule.sum_mem
  intro r _
  apply Submodule.smul_mem
  rw [rectangle_tensor]
  exact (GivenChronologicalCreation.kernelRectangle_val D basis n (rectangle S r)) ▸
    (GivenChronologicalCreation.kernelRectangle D basis n (rectangle S r)).property

/-- Genuine restriction of the full spatial action to original chronological tensors. -/
def kernel (n : ℕ) : K n →L[ℝ] K n :=
  ((M n).comp (K n).subtypeL).codRestrict _ (fun h ↦ mapsTo_kernel S D basis n h.property)

theorem kernel_rectangle (n : ℕ) (r : Q) :
    kernel S D basis n (GivenChronologicalCreation.kernelRectangle D basis n r) =
      GivenChronologicalCreation.kernelRectangle D basis n (rectangle S r) := by
  apply Subtype.ext
  change M n (GivenChronologicalCreation.kernelRectangle D basis n r).val = _
  simp only [GivenChronologicalCreation.kernelRectangle_val, rectangle_tensor]

/-- The temporal tensor contraction commutes with genuine permutation averaging. -/
theorem projection_kernel (n : ℕ) (h : K n) :
    HilbertSymmetrization.projection T n (kernel S D basis n h).val =
      TensorContractionPower.symmetric (TemporalContractionLift.operator S) n
        (HilbertSymmetrization.projection T n h.val) := by
  apply Subtype.ext
  change average T n (M n h.val) = M n (average T n h.val)
  unfold PAM.OrderedWienerTensor.average
  simp only [smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum,
    TensorContractionPower.operator_permute]

local instance valueNormedSpace (n : ℕ) : NormedSpace ℝ (V n) :=
  Completion.instNormedSpace ℝ (H ⊗[ℝ] K n)

/-- Apply the contraction to the last spatial coordinate and every earlier time-space slot. -/
def rowValue (n : ℕ) : V n →L[ℝ] V n :=
  (TensorProduct.mapL S (kernel S D basis n)).completion

theorem rowValue_tmul (n : ℕ) (v : H) (h : K n) :
    rowValue S D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : V n) =
      (((S v) ⊗ₜ[ℝ] kernel S D basis n h : H ⊗[ℝ] K n) : V n) := by
  rw [rowValue, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]

/-- The actual deterministic final-time row slits precisely into the same-time last
spatial contraction and the contraction on the chronological prior kernel. -/
theorem row_kernel (n : ℕ) (h : K (n + 1)) :
    GivenChronologicalRows.row D basis n (kernel S D basis (n + 1) h) =
      (rowValue S D basis n).compLpL 2 Time (GivenChronologicalRows.row D basis n h) := by
  have he := ChronologicalRectangleDensity.ext_rectangles D basis (n + 1)
    ((GivenChronologicalRows.row D basis n).toContinuousLinearMap.comp (kernel S D basis (n + 1)))
    (((rowValue S D basis n).compLpL 2 Time).comp
      (GivenChronologicalRows.row D basis n).toContinuousLinearMap) (fun r ↦ by
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
          kernel_rectangle, GivenRowRectangles.row_rectangle]
        simp only [PositiveTimeFieldRealization.interval, map_indicator,
          GivenRowRectangles.rectangleValue,
          rowValue_tmul, kernel_rectangle, rectangle])
  exact congrArg (fun L : K (n + 1) →L[ℝ] Lp (V n) 2 Time ↦ L h) he

end BCCK.ChronologicalSpatialContraction
