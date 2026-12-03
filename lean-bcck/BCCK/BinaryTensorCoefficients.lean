module
public import BCCK.PureTensorBinary
public import BCCK.HilbertSymmetrization
public import PAM.WienerDiagonalTensor
public import Mathlib.Data.Finset.Powerset

/-! # Coefficients of an actual symmetric tensor power of a binary sum -/

@[expose] public section
open Finset UniformSpace
open scoped TensorProduct BigOperators
noncomputable section
namespace BCCK.BinaryTensorCoefficients
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "P" => HilbertSymmetrization.projection H

/-- The actual coefficient is the sum of the symmetric tensors with that number of first slots. -/
def coefficient (k : ℕ) (u v : H) (n : ℕ) : SymmetricPower H k :=
  ∑ S ∈ (univ : Finset (Fin k)).powersetCard n,
    P k (pureHilbert H (S.piecewise (fun _ ↦ u) (fun _ ↦ v)))

/-- The full finite polynomial identity holds in the actual original symmetric completion. -/
theorem diagonal_add (k : ℕ) (a : ℝ) (u v : H) :
    PAM.WienerDiagonalTensor.diagonal H k (a • u+v) =
      ∑ n ∈ range (k+1), a^n • coefficient k u v n := by
  let f := fun S : Finset (Fin k) ↦ a^S.card •
    P k (pureHilbert H (S.piecewise (fun _ ↦ u) (fun _ ↦ v)))
  have hdiag (h : H) : PAM.WienerDiagonalTensor.diagonal H k h =
      P k (pureHilbert H (fun _ : Fin k ↦ h)) := by
    apply Subtype.ext
    rw [PAM.WienerDiagonalTensor.val_diagonal,HilbertSymmetrization.projection_pure]
    exact (PAM.WienerDiagonalTensor.val_diagonal H k h).symm.trans rfl
  rw [hdiag,PureTensorBinary.pure_add,map_sum]
  simp only [map_smul]
  change ∑ S, f S = _
  have hmap : ∀ S ∈ (univ : Finset (Finset (Fin k))), S.card ∈ range (k+1) := by
    intro S _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← sum_fiberwise_of_maps_to hmap f]
  apply Finset.sum_congr rfl
  intro n hn
  rw [coefficient, Finset.smul_sum]
  have he : (univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card = n) =
      (univ : Finset (Fin k)).powersetCard n := by
    ext S
    simp
  rw [← he]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [f,(mem_filter.mp hS).2]

end BCCK.BinaryTensorCoefficients
