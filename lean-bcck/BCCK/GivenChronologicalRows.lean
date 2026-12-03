module

public import BCCK.GivenChronologicalCreation
public import PAM.OrderedWienerCausalCompatibility

/-! # Original deterministic last-time tensor rows

The completed tensor of an original spatial vector and an original prior
chronological kernel is transported onto. Random coefficients are constructed
by applying the actual prior integral to that factor, without spatial evaluation.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped Topology NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
namespace BCCK.GivenChronologicalRows

private theorem completion_inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E ≃ₗᵢ[ℝ] F) (x : Completion E) :
    J.symm.toLinearIsometry.completion (J.toLinearIsometry.completion x) = x := by
  refine Completion.induction_on x
    (isClosed_eq (J.symm.toLinearIsometry.completion.continuous.comp
      J.toLinearIsometry.completion.continuous) continuous_id) ?_
  intro e
  rw [LinearIsometry.completion_apply_coe, LinearIsometry.completion_apply_coe,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]

/-- Onto completion of a genuine original Hilbert isometry, proved with its actual inverse. -/
def completionEquivalence {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E ≃ₗᵢ[ℝ] F) : Completion E ≃ₗᵢ[ℝ] Completion F :=
  LinearIsometryEquiv.ofSurjective J.toLinearIsometry.completion (fun y ↦
    ⟨J.symm.toLinearIsometry.completion y,
      by simpa only [LinearIsometryEquiv.symm_symm] using completion_inverse J.symm y⟩)

/-- The actual completed equivalence keeps every original algebraic vector. -/
theorem completionEquivalence_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E ≃ₗᵢ[ℝ] F) (x : E) : completionEquivalence J (x : Completion E) =
      (J x : Completion F) :=
  LinearIsometry.completion_apply_coe J.toLinearIsometry x

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "K" => GivenChronologicalCreation.Kernel D basis

/-- Actual completed original spatial/prior-chronological tensor space. -/
abbrev Value (n : ℕ) := Completion (H ⊗[ℝ] K n)

/-- Onto original prior-kernel realization, with the unchanged chronological tensor norm. -/
def priorEquivalence (n : ℕ) : PAM.OrderedWienerCompletion.Hilbert G N n ≃ₗᵢ[ℝ] K n :=
  (PAM.OrderedWienerCompletion.hilbertEquiv G N n).symm.trans
    (GivenChronologicalCreation.kernelEquivalence D basis n)

/-- Genuine onto correspondence of the two-factor completed tensor spaces. -/
def valueEquivalence (n : ℕ) : PAM.OrderedWienerRows.Value G N n ≃ₗᵢ[ℝ] Value D basis n :=
  completionEquivalence (TensorProduct.congrIsometry SE (priorEquivalence D basis n))

omit [P.IsComplete] in
/-- The completed value transport keeps each literal original pair of tensor factors. -/
theorem valueEquivalence_tmul (n : ℕ)
    (v : PAM.SpatialCovarianceHilbert.Hilbert (PAM.SpatialCovarianceHilbert.ofGraphNoise G N))
    (h : PAM.OrderedWienerCompletion.Hilbert G N n) :
    valueEquivalence D basis n ((v ⊗ₜ[ℝ] h : _ ⊗[ℝ] _) : PAM.OrderedWienerRows.Value G N n) =
      ((SE v ⊗ₜ[ℝ] priorEquivalence D basis n h : H ⊗[ℝ] K n) : Value D basis n) := by
  exact completionEquivalence_coe
    (TensorProduct.congrIsometry SE (priorEquivalence D basis n)) (v ⊗ₜ[ℝ] h)

/-- Actual source random coefficient: apply the prior integral to the prior tensor factor. -/
def coefficient (n : ℕ) : Value D basis n →ₗᵢ[ℝ] Lp H 2 P :=
  (PAM.ScalarTensorLp.realize P).comp (PAM.CompletedTensorMap.map LinearIsometry.id
    (GivenChronologicalCreation.orderedIntegral D basis n))

/-- The coefficient of an original pure tensor is the earlier integral times its original vector. -/
theorem coefficient_tmul (n : ℕ) (v : H) (h : K n) :
    coefficient D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : Value D basis n) =
      PAM.ScalarTensorLp.row P v (GivenChronologicalCreation.orderedIntegral D basis n h) := by
  change PAM.ScalarTensorLp.realize P
    (PAM.CompletedTensorMap.map LinearIsometry.id
      (GivenChronologicalCreation.orderedIntegral D basis n)
      ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : Value D basis n)) = _
  rw [PAM.CompletedTensorMap.map_tmul]
  exact PAM.ScalarTensorLp.realize_tmul P v _

/-- Its actual original sample representative has no point-vector or point-evaluation assumption. -/
theorem coefficient_tmul_ae (n : ℕ) (v : H) (h : K n) :
    coefficient D basis n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : Value D basis n) =ᵐ[P]
      (fun ω ↦ GivenChronologicalCreation.orderedIntegral D basis n h ω • v) := by
  rw [coefficient_tmul]
  exact PAM.ScalarTensorLp.row_ae_eq P v _

omit [P.IsComplete] in
private theorem spatial_row (v : PAM.SpatialCovarianceHilbert.Hilbert
    (PAM.SpatialCovarianceHilbert.ofGraphNoise G N)) (f : Lp ℝ 2 P) :
    HilbertLpTransport.equivalence P SE (PAM.ScalarTensorLp.row P v f) =
      PAM.ScalarTensorLp.row P (SE v) f := by
  apply Lp.ext
  filter_upwards [HilbertLpTransport.equivalence_ae P SE (PAM.ScalarTensorLp.row P v f),
    PAM.ScalarTensorLp.row_ae_eq P v f, PAM.ScalarTensorLp.row_ae_eq P (SE v) f] with ω hω hv hf
  erw [hω, hv, hf]
  exact (SE).map_smul (f ω) v

/-- The independently constructed source coefficient intertwines the actual earlier generic integral. -/
theorem coefficient_equivalence (n : ℕ) (v : PAM.OrderedWienerRows.Value G N n) :
    coefficient D basis n (valueEquivalence D basis n v) =
      HilbertLpTransport.equivalence P SE (PAM.OrderedWienerCoefficient.realize G N n v) := by
  refine Completion.induction_on v
    (isClosed_eq ((coefficient D basis n).continuous.comp (valueEquivalence D basis n).continuous)
      ((HilbertLpTransport.equivalence P SE).continuous.comp
        (PAM.OrderedWienerCoefficient.realize G N n).continuous)) ?_
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul a h =>
    erw [valueEquivalence_tmul, coefficient_tmul,
      PAM.OrderedWienerCoefficient.realize_tmul, spatial_row]
    congr 1
    change PAM.OrderedWienerCompletion.integral G N n
      ((GivenChronologicalCreation.kernelEquivalence D basis n).symm
        (GivenChronologicalCreation.kernelEquivalence D basis n
          ((PAM.OrderedWienerCompletion.hilbertEquiv G N n).symm h))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  | add a b ha hb =>
    simp only [Completion.coe_add, map_add]
    erw [(HilbertLpTransport.equivalence P SE).map_add]
    exact congrArg₂ (· + ·) ha hb

/-- Onto original deterministic last-time value rows, on the same original time measure. -/
def rowEquivalence (n : ℕ) :
    Lp (PAM.OrderedWienerRows.Value G N n) 2 PAM.HilbertStepEnergy.timeMeasure ≃ₗᵢ[ℝ]
      Lp (Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure :=
  HilbertLpTransport.equivalence (E := PAM.OrderedWienerRows.Value G N n)
    (F := Value D basis n) PAM.HilbertStepEnergy.timeMeasure (valueEquivalence D basis n)

/-- Independently defined original deterministic last-time row of any chronological kernel. -/
def row (n : ℕ) : K (n + 1) →ₗᵢ[ℝ] Lp (Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure :=
  (rowEquivalence D basis n).toLinearIsometry.comp
    ((PAM.OrderedWienerRows.realize G N n).comp
      (GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).symm.toLinearIsometry)

/-- Actual original H-valued randomization of a deterministic last-time row. -/
def randomize (n : ℕ) :
    Lp (Value D basis n) 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ] Lp H 2 ν :=
  (HilbertLpTransport.equivalence ν SE).toLinearIsometry.comp
    ((PAM.OrderedWienerCoefficient.product G N n).comp
      (rowEquivalence D basis n).symm.toLinearIsometry)

/-- Whole-completion original last-row compatibility with the actual predictable creation map. -/
theorem randomize_row (n : ℕ) (h : K (n + 1)) :
    randomize D basis n (row D basis n h) = (GivenChronologicalCreation.lift D basis n h).val := by
  change HilbertLpTransport.equivalence ν SE (PAM.OrderedWienerCoefficient.product G N n
    ((rowEquivalence D basis n).symm ((rowEquivalence D basis n)
      (PAM.OrderedWienerRows.realize G N n
        ((GivenChronologicalCreation.kernelEquivalence D basis (n + 1)).symm h))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, PAM.OrderedWienerCausalCompatibility.product_realize]
  rfl

/-- The original randomized deterministic row is genuinely predictable, not postulated adapted. -/
theorem randomize_row_predictable (n : ℕ) (h : K (n + 1)) :
    randomize D basis n (row D basis n h) ∈
      lpMeas H ℝ D.filtration.predictable 2 ν := by
  rw [randomize_row]
  exact (GivenChronologicalCreation.lift D basis n h).property

end BCCK.GivenChronologicalRows
