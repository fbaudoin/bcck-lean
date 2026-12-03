module
public import BCCK.NoiseVectorTensor
public import BCCK.WienerDivergenceRowEnergy
public import BCCK.GaussianGradientDomain

/-! # Genuine homogeneous fields in the original vector-valued noise space -/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace BCCK.WienerVectorNoise
open PAM.OrderedWienerTensor FiniteWienerPolynomials WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- Original-noise-measurable Hilbert-vector-valued L², not all ambient vector L². -/
abbrev Space := lpMeas (TemporalNoise.Space H) ℝ (GivenNoiseSigma.sourceSigma D) 2 P
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Actual scalar/vector noise tensor equivalence retaining the original sub-sigma algebra. -/
def realization : Completion (T ⊗[ℝ] NoiseL2 D) ≃ₗᵢ[ℝ] Space D :=
  NoiseVectorTensor.equivalence (GivenNoiseSigma.sourceSigma D) P (GivenNoiseSigma.sourceSigma_le D)

/-- Completed genuine symmetric coefficients realized in original vector noise L². -/
def field (n : ℕ) : Rows (H := H) n →L[ℝ] Space D :=
  (realization D).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (TensorProduct.mapL (ContinuousLinearMap.id ℝ T) (gradeIntegral D basis n)).completion

/-- Each original pure field retains its actual scalar-noise tensor class. -/
theorem field_tmul (n : ℕ) (h : T) (g : SymmetricPower T n) :
    field D basis n ((h ⊗ₜ[ℝ] g : T ⊗[ℝ] SymmetricPower T n) : Rows (H := H) n) =
      realization D ((h ⊗ₜ[ℝ] gradeIntegral D basis n g : T ⊗[ℝ] NoiseL2 D) :
        Completion (T ⊗[ℝ] NoiseL2 D)) := by
  change realization D ((TensorProduct.mapL (ContinuousLinearMap.id ℝ T)
    (gradeIntegral D basis n)).completion _) = _
  rw [ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ContinuousLinearMap.id_apply]

/-- Original vector-noise realization agrees with the unchanged actual ambient homogeneous field. -/
theorem coe_field (n : ℕ) (c : Rows (H := H) n) :
    (field D basis n c).val = WienerDivergenceRows.field D basis n c := by
  refine Completion.induction_on c
    (isClosed_eq (((Space D).subtypeL).continuous.comp (field D basis n).continuous)
      (WienerDivergenceRows.field D basis n).continuous) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h g =>
    rw [field_tmul, WienerDivergenceRows.field_tmul]
    exact NoiseVectorTensor.ambient_tmul (GivenNoiseSigma.sourceSigma D) P
      (GivenNoiseSigma.sourceSigma_le D) h (gradeIntegral D basis n g)
  | add x y hx hy => simp only [Completion.coe_add, map_add, Submodule.coe_add, hx, hy]

/-- Every actual homogeneous row is measurable in exactly the original noise information. -/
theorem field_mem (n : ℕ) (c : Rows (H := H) n) :
    WienerDivergenceRows.field D basis n c ∈ Space D := by
  rw [← coe_field]
  exact (field D basis n c).property

/-- Exact original factorial energy also holds in original vector noise L². -/
theorem norm_field_sq (n : ℕ) (c : Rows (H := H) n) :
    ‖field D basis n c‖ ^ 2 = (n.factorial : ℝ) * ‖c‖ ^ 2 := by
  change ‖(field D basis n c).val‖ ^ 2 = _
  rw [coe_field, WienerDivergenceRowEnergy.norm_field_sq]

/-- Distinct original vector noise grades are genuinely orthogonal. -/
theorem inner_field_of_ne (m n : ℕ) (hmn : m ≠ n)
    (c : Rows (H := H) m) (d : Rows (H := H) n) :
    inner ℝ (field D basis m c) (field D basis n d) = 0 := by
  change inner ℝ (field D basis m c).val (field D basis n d).val = _
  rw [coe_field, coe_field]
  exact WienerDivergenceRowEnergy.inner_field_of_ne D basis m n hmn c d

end BCCK.WienerVectorNoise
