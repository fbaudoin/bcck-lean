module
public import BCCK.WienerDivergenceRows

/-! # Actual homogeneous Gaussian row and divergence energies

The completed random-row realization has exact n! energy. Creation retains
its literal FULL symmetric projection; its energy is bounded by degree n+1
but it need not preserve every unsymmetrized coefficient norm.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace BCCK.WienerDivergenceRowEnergy
open PAM.OrderedWienerTensor WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local instance tensorBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (T ⊗[ℝ] SymmetricPower T n) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := T ⊗[ℝ] SymmetricPower T n)
local instance rowsNormedSpace (n : ℕ) : NormedSpace ℝ (Rows (H := H) n) :=
  Completion.instNormedSpace ℝ (T ⊗[ℝ] SymmetricPower T n)

/-- The actual row realization agrees with retained-slot integration on its actual inserted tensor. -/
theorem field_eq_firstSlot (n : ℕ) (c : Rows (H := H) n) :
    field D basis n c = WienerChaosGradient.firstSlot D basis n (tensor (H := H) n c) := by
  refine Completion.induction_on c
    (isClosed_eq (field D basis n).continuous
      ((WienerChaosGradient.firstSlot D basis n).continuous.comp (tensor (H := H) n).continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h g => rw [field_tmul, tensor_tmul, WienerDivergenceCreation.firstSlot_prepend]
  | add x y hx hy => simp only [Completion.coe_add, map_add, hx, hy]

omit [CompleteSpace H] in
/-- Actual inserted completed row tensors retain their proved symmetric tail. -/
theorem rightAverage_tensor (n : ℕ) (c : Rows (H := H) n) :
    WienerTailSymmetry.rightAverage T n (tensor (H := H) n c) =
      WienerTailSymmetry.split T n (tensor (H := H) n c) := by
  refine Completion.induction_on c
    (isClosed_eq ((WienerTailSymmetry.rightAverage T n).continuous.comp
      (tensor (H := H) n).continuous) ((WienerTailSymmetry.split T n).continuous.comp
        (tensor (H := H) n).continuous)) ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul h g => rw [tensor_tmul, WienerDivergenceCreation.rightAverage_prepend]
  | add x y hx hy => simp only [Completion.coe_add, map_add, hx, hy]

/-- Exact original homogeneous field norm, for EVERY completed coefficient. -/
theorem norm_field_sq (n : ℕ) (c : Rows (H := H) n) :
    ‖field D basis n c‖ ^ 2 = (n.factorial : ℝ) * ‖c‖ ^ 2 := by
  rw [field_eq_firstSlot, WienerGradientEnergy.norm_firstSlot_sq, rightAverage_tensor,
    (WienerTailSymmetry.split T n).norm_map, (tensor (H := H) n).norm_map]

/-- Distinct actual homogeneous original fields are genuinely orthogonal. -/
theorem inner_field_of_ne (m n : ℕ) (hmn : m ≠ n)
    (c : Rows (H := H) m) (d : Rows (H := H) n) :
    inner ℝ (field D basis m c) (field D basis n d) = 0 := by
  rw [field_eq_firstSlot, field_eq_firstSlot]
  exact WienerChaosGradient.inner_firstSlot_of_ne D basis m n hmn _ _

/-- Exact creation energy retains the ORIGINAL full symmetric projection of its inserted tensor. -/
theorem norm_output_sq (n : ℕ) (c : Rows (H := H) n) :
    ‖output D basis n c‖ ^ 2 = ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n c)‖ ^ 2 := by
  change ‖HilbertWienerTransport.integral D basis (n + 1)
    (HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n c))‖ ^ 2 = _
  exact HilbertWienerTransport.norm_integral_sq D basis (n + 1) _

/-- Every actual completed homogeneous divergence has its genuine degree-weighted field bound. -/
theorem norm_output_sq_le (n : ℕ) (c : Rows (H := H) n) :
    ‖output D basis n c‖ ^ 2 ≤ (n + 1 : ℝ) * ‖field D basis n c‖ ^ 2 := by
  rw [norm_output_sq, norm_field_sq]
  have hp := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (HilbertSymmetrization.norm_projection_le T (n + 1) (tensor (H := H) n c))
  calc
    _ ≤ ((n + 1).factorial : ℝ) * ‖tensor (H := H) n c‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = _ := by rw [(tensor (H := H) n).norm_map, Nat.factorial_succ]; push_cast; ring

/-- Actual scalar creations of distinct homogeneous field orders are orthogonal. -/
theorem inner_output_of_ne (m n : ℕ) (hmn : m ≠ n)
    (c : Rows (H := H) m) (d : Rows (H := H) n) :
    inner ℝ (output D basis m c) (output D basis n d) = 0 := by
  change inner ℝ (HilbertWienerTransport.integral D basis (m + 1) _)
    (HilbertWienerTransport.integral D basis (n + 1) _) = 0
  exact HilbertWienerTransport.inner_integral_of_ne D basis (m + 1) (n + 1)
    (fun he ↦ hmn (Nat.succ.inj he)) _ _

end BCCK.WienerDivergenceRowEnergy
