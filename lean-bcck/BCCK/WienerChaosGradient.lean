module

public import BCCK.MultipleWienerIntegral
public import PAM.ScalarTensorLp
public import PAM.TensorCompletion
public import PAM.WienerDiagonalTensor

/-! # Actual finite-order Wiener tensor gradient components

One original tensor slot is retained as a temporal Hilbert vector, and its
remaining slots are integrated against the same original noise. These bounded
finite-order maps precede construction of the closed Malliavin derivative and
its adjoint; those unbounded operators are not assumed here.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct ENNReal
noncomputable section
namespace BCCK.WienerChaosGradient
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H

/-- Actual integration of the remaining slots, keeping the first original Hilbert slot. -/
def firstSlot (n : ℕ) : HilbertPower T (n + 1) →L[ℝ] Lp T 2 P :=
  (PAM.ScalarTensorLp.realize P).toContinuousLinearMap.comp
    ((TensorProduct.mapL (ContinuousLinearMap.id ℝ T)
      (MultipleWienerIntegral.integral D basis n)).completion.comp
        (PAM.TensorCompletion.right (E := T) (F := Power T n)).toLinearIsometry.toContinuousLinearMap)

/-- Each finite original pure tensor keeps its literal first vector and integrates its true tail. -/
theorem firstSlot_pure (n : ℕ) (f : Fin (n + 1) → T) :
    firstSlot D basis n (pureHilbert T f) =
      PAM.ScalarTensorLp.row P (f 0)
        (MultipleWienerIntegral.integral D basis n (pureHilbert T (fun i ↦ f i.succ))) := by
  change PAM.ScalarTensorLp.realize P
    ((TensorProduct.mapL (ContinuousLinearMap.id ℝ T)
      (MultipleWienerIntegral.integral D basis n)).completion
        (PAM.TensorCompletion.rightMap
          ((f 0 ⊗ₜ[ℝ] pure T (fun i ↦ f i.succ) : T ⊗[ℝ] Power T n) :
            Completion (T ⊗[ℝ] Power T n)))) = _
  rw [PAM.TensorCompletion.rightMap_tmul, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, PAM.ScalarTensorLp.realize_tmul]
  rfl

/-- The actual positive-order gradient component has its exact original integer multiplicity. -/
def component (n : ℕ) : SymmetricPower T (n + 1) →L[ℝ] Lp T 2 P :=
  (n + 1 : ℝ) • ((firstSlot D basis n).comp (symmetricSubmodule T (n + 1)).subtypeL)

/-- The exact original diagonal tensor gives the canonical n-th integral times its retained vector. -/
theorem component_diagonal (n : ℕ) (h : T) :
    component D basis n (PAM.WienerDiagonalTensor.diagonal T (n + 1) h) =
      (n + 1 : ℝ) • PAM.ScalarTensorLp.row P h
        (MultipleWienerIntegral.integral D basis n
          (PAM.WienerDiagonalTensor.diagonal T n h).val) := by
  change (n + 1 : ℝ) • firstSlot D basis n
    (PAM.WienerDiagonalTensor.diagonal T (n + 1) h).val = _
  rw [PAM.WienerDiagonalTensor.val_diagonal, firstSlot_pure,
    PAM.WienerDiagonalTensor.val_diagonal]

/-- The finite component has the literal original vector-valued sample representative. -/
theorem component_diagonal_ae (n : ℕ) (h : T) :
    component D basis n (PAM.WienerDiagonalTensor.diagonal T (n + 1) h) =ᵐ[P]
      (fun ω ↦ ((n + 1 : ℝ) * MultipleWienerIntegral.integral D basis n
        (PAM.WienerDiagonalTensor.diagonal T n h).val ω) • h) := by
  rw [component_diagonal]
  filter_upwards [Lp.coeFn_smul (n + 1 : ℝ)
    (PAM.ScalarTensorLp.row P h (MultipleWienerIntegral.integral D basis n
      (PAM.WienerDiagonalTensor.diagonal T n h).val)),
    PAM.ScalarTensorLp.row_ae_eq P h (MultipleWienerIntegral.integral D basis n
      (PAM.WienerDiagonalTensor.diagonal T n h).val)] with ω hs hr
  rw [hs, Pi.smul_apply, hr, smul_smul]

/-- Retained-slot pairings preserve the actual spatial/tail covariance factorization. -/
theorem inner_firstSlot_pure (m n : ℕ) (f : Fin (m + 1) → T) (g : Fin (n + 1) → T) :
    inner ℝ (firstSlot D basis m (pureHilbert T f)) (firstSlot D basis n (pureHilbert T g)) =
      inner ℝ (f 0) (g 0) * inner ℝ
        (MultipleWienerIntegral.integral D basis m (pureHilbert T (fun i ↦ f i.succ)))
        (MultipleWienerIntegral.integral D basis n (pureHilbert T (fun i ↦ g i.succ))) := by
  rw [firstSlot_pure, firstSlot_pure, PAM.ScalarTensorLp.inner_row]

/-- Distinct original chaos orders give orthogonal vector-valued retained-slot images. -/
theorem inner_firstSlot_of_ne (m n : ℕ) (hmn : m ≠ n)
    (f : HilbertPower T (m + 1)) (g : HilbertPower T (n + 1)) :
    inner ℝ (firstSlot D basis m f) (firstSlot D basis n g) = 0 := by
  have hpure (h : Fin (m + 1) → T) (y : HilbertPower T (n + 1)) :
      inner ℝ (firstSlot D basis m (pureHilbert T h)) (firstSlot D basis n y) = 0 := by
    have he := continuousLinearMap_ext_pure T
      ((innerSL ℝ (firstSlot D basis m (pureHilbert T h))).comp (firstSlot D basis n))
      (0 : HilbertPower T (n + 1) →L[ℝ] ℝ) (fun k ↦ by
        change inner ℝ (firstSlot D basis m (pureHilbert T h))
          (firstSlot D basis n (pureHilbert T k)) = (0 : ℝ)
        rw [inner_firstSlot_pure, MultipleWienerIntegral.inner_integral_of_ne D basis m n hmn, mul_zero])
    exact congrArg (fun L ↦ L y) he
  have he := continuousLinearMap_ext_pure T
    ((innerSL ℝ (firstSlot D basis n g)).comp (firstSlot D basis m))
    (0 : HilbertPower T (m + 1) →L[ℝ] ℝ) (fun h ↦ by
      change inner ℝ (firstSlot D basis n g)
        (firstSlot D basis m (pureHilbert T h)) = (0 : ℝ)
      rw [real_inner_comm]
      exact hpure h g)
  rw [real_inner_comm]
  exact congrArg (fun L ↦ L f) he

/-- The actual finite gradient components of different source chaoses are orthogonal. -/
theorem inner_component_of_ne (m n : ℕ) (hmn : m ≠ n)
    (f : SymmetricPower T (m + 1)) (g : SymmetricPower T (n + 1)) :
    inner ℝ (component D basis m f) (component D basis n g) = 0 := by
  change inner ℝ ((m + 1 : ℝ) • firstSlot D basis m f.val)
    ((n + 1 : ℝ) • firstSlot D basis n g.val) = 0
  rw [real_inner_smul_left, real_inner_smul_right,
    inner_firstSlot_of_ne D basis m n hmn, mul_zero, mul_zero]

/-- The first source noise kernel has the literal constant original Hilbert-vector derivative. -/
theorem component_first_ae (h : T) :
    component D basis 0 (PAM.OrderedWienerCompatibility.firstTensor T h) =ᵐ[P] (fun _ ↦ h) := by
  rw [PAM.OrderedWienerCompatibility.firstTensor_apply]
  change component D basis 0 (PAM.WienerDiagonalTensor.diagonal T 1 h) =ᵐ[P] _
  have hzero : MultipleWienerIntegral.integral D basis 0
      (PAM.WienerDiagonalTensor.diagonal T 0 h).val = PAM.OrderedWienerFull.constant D.indexedNoise 1 := by
    rw [MultipleWienerIntegral.integral_symmetric, PAM.WienerDiagonalTensor.diagonal_zero,
      HilbertWienerTransport.integral_zero]
  have he := component_diagonal_ae D basis 0 h
  rw [hzero] at he
  filter_upwards [he, PAM.OrderedWienerFull.constant_ae_eq D.indexedNoise (1 : ℝ)] with ω hω hc
  simpa only [Nat.cast_zero, zero_add, one_mul, hc, one_smul] using hω

end BCCK.WienerChaosGradient
