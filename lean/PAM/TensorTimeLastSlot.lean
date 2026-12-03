module

public import PAM.TensorTimePower
public import PAM.OrderedWienerSymmetric
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Appending a spatial vector to a completed tensor

The last-slot operation is constructed by the original completed tensor product
and a slot rotation. It preserves the exact product norm and commutes with
unconditional Hilbert-space sums. No spatial covariance bound is required.
-/

@[expose] public section

open UniformSpace
open scoped TensorProduct

noncomputable section

namespace PAM.TensorTimeLastSlot

universe u
variable (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Append one fixed spatial vector after an arbitrary completed prefix tensor. -/
def appendLast (n : ℕ) (v : S) :
    OrderedWienerTensor.HilbertPower S n →L[ℝ] OrderedWienerTensor.HilbertPower S (n + 1) :=
  ((OrderedWienerTensor.permute S (finRotate (n + 1))).toContinuousLinearMap.comp
    (TensorTimePower.collapse S n).toLinearIsometry.toContinuousLinearMap).comp
      ((TensorLp.vector (S := S) (A := OrderedWienerTensor.HilbertPower S n)).flip v)

/-- The constructed map is the original prepend operation followed by rotation. -/
theorem appendLast_eq (n : ℕ) (v : S) (w : OrderedWienerTensor.HilbertPower S n) :
    appendLast S n v w = OrderedWienerTensor.permute S (finRotate (n + 1))
      (TensorTimePower.prepend S n v w) := rfl

/-- On every pure tensor, appending really places the new vector in the final slot. -/
theorem appendLast_pure (n : ℕ) (v : S) (w : Fin n → S) :
    appendLast S n v (OrderedWienerTensor.pureHilbert S w) =
      OrderedWienerTensor.pureHilbert S (Fin.snoc w v) := by
  rw [appendLast_eq, TensorTimePower.prepend_pure, OrderedWienerTensor.permute_pureHilbert]
  congr 1
  exact (Fin.snoc_eq_cons_rotate w v).symm

/-- The last-slot map has the exact product norm on the entire completed domain. -/
theorem norm_appendLast (n : ℕ) (v : S) (w : OrderedWienerTensor.HilbertPower S n) :
    ‖appendLast S n v w‖ = ‖v‖ * ‖w‖ := by
  rw [appendLast_eq, (OrderedWienerTensor.permute S (finRotate (n + 1))).norm_map]
  change ‖TensorTimePower.collapse S n
    ((v ⊗ₜ[ℝ] w : S ⊗[ℝ] OrderedWienerTensor.HilbertPower S n) :
      Completion (S ⊗[ℝ] OrderedWienerTensor.HilbertPower S n))‖ = _
  rw [(TensorTimePower.collapse S n).norm_map, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Scalar coefficients on the prefix retain their exact value after appending. -/
theorem appendLast_smul (n : ℕ) (v : S) (c : ℝ)
    (w : OrderedWienerTensor.HilbertPower S n) :
    appendLast S n v (c • w) = c • appendLast S n v w := map_smul _ _ _

/-- Appending commutes with every genuinely convergent unconditional prefix sum. -/
theorem appendLast_hasSum {ι : Type*} (n : ℕ) (v : S)
    {w : ι → OrderedWienerTensor.HilbertPower S n}
    {z : OrderedWienerTensor.HilbertPower S n} (hw : HasSum w z) :
    HasSum (fun i ↦ appendLast S n v (w i)) (appendLast S n v z) :=
  (appendLast S n v).hasSum hw

/-- A summable spatial prefix series may be appended without exchanging an
unjustified stochastic or pointwise limit. -/
theorem appendLast_tsum {ι : Type*} (n : ℕ) (v : S)
    (w : ι → OrderedWienerTensor.HilbertPower S n) (hw : Summable w) :
    appendLast S n v (∑' i, w i) = ∑' i, appendLast S n v (w i) :=
  (appendLast S n v).map_tsum hw

end PAM.TensorTimeLastSlot
