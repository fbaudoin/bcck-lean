module
public import BCCK.WienerDivergenceCreation
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Actual full symmetrization of chronological last-slot creation

Averaging a retained tail and moving the last slot to the front preserve the
literal full symmetric tensor. All identities hold in the actual completed
original tensor powers, including degree zero.
-/

@[expose] public section
open UniformSpace
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WienerCreationSymmetry
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "T" => TemporalNoise.Space H

/-- Full symmetrization is unchanged by any actual permutation of the original input. -/
theorem projection_permute (n : ℕ) (p : Equiv.Perm (Fin n)) (x : HilbertPower T n) :
    HilbertSymmetrization.projection T n (permute T p x) =
      HilbertSymmetrization.projection T n x := by
  classical
  apply Subtype.ext
  simp only [HilbertSymmetrization.coe_projection, average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, permute_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q ↦ permute T q x)

/-- Averaging only tail permutations does not change the original full symmetric projection. -/
theorem projection_tailAverage (n : ℕ) (x : HilbertPower T (n + 1)) :
    HilbertSymmetrization.projection T (n + 1) (WienerTailSymmetry.average T n x) =
      HilbertSymmetrization.projection T (n + 1) x := by
  classical
  simp only [WienerTailSymmetry.average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum, projection_permute,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

/-- Actual tail averaging of a prepended tensor is prepending its actual tail average. -/
theorem tailAverage_prepend (n : ℕ) (h : T) (g : HilbertPower T n) :
    WienerTailSymmetry.average T n (WienerDivergenceCreation.prepend (H := H) n h g) =
      WienerDivergenceCreation.prepend (H := H) n h (average T n g) := by
  apply (WienerTailSymmetry.split T n).injective
  change ((WienerTailSymmetry.split T n).toLinearIsometry.toContinuousLinearMap.comp
    (WienerTailSymmetry.average T n)) (WienerDivergenceCreation.prepend (H := H) n h g) = _
  rw [← WienerTailSymmetry.rightAverage_eq]
  change (TensorProduct.mapL (ContinuousLinearMap.id ℝ T) (average T n)).completion
    (WienerTailSymmetry.split T n (WienerDivergenceCreation.prepend (H := H) n h g)) = _
  rw [WienerDivergenceCreation.split_prepend, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply, WienerDivergenceCreation.split_prepend]

/-- Averaging the genuine completed tail before creation preserves the full symmetric output. -/
theorem projection_prepend_average (n : ℕ) (h : T) (g : HilbertPower T n) :
    HilbertSymmetrization.projection T (n + 1)
      (WienerDivergenceCreation.prepend (H := H) n h (average T n g)) =
      HilbertSymmetrization.projection T (n + 1)
        (WienerDivergenceCreation.prepend (H := H) n h g) := by
  rw [← tailAverage_prepend, projection_tailAverage]

/-- Actual tensor prepending preserves the literal original finite pure factors. -/
theorem prepend_pure (n : ℕ) (h : T) (g : Fin n → T) :
    WienerDivergenceCreation.prepend (H := H) n h (pureHilbert T g) =
      pureHilbert T (Fin.cons h g) := by
  apply (WienerTailSymmetry.split T n).injective
  rw [WienerDivergenceCreation.split_prepend, WienerTailSymmetry.split_pure]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Original last-slot chronological pure creation has precisely the FULL source symmetrization. -/
theorem projection_prepend_snoc (n : ℕ) (h : T) (g : Fin n → T) :
    HilbertSymmetrization.projection T (n + 1)
      (WienerDivergenceCreation.prepend (H := H) n h
        (HilbertSymmetrization.projection T n (pureHilbert T g)).val) =
      HilbertSymmetrization.projection T (n + 1) (pureHilbert T (Fin.snoc g h)) := by
  change HilbertSymmetrization.projection T (n + 1)
    (WienerDivergenceCreation.prepend (H := H) n h (average T n (pureHilbert T g))) = _
  rw [projection_prepend_average, prepend_pure, Fin.snoc_eq_cons_rotate]
  change HilbertSymmetrization.projection T (n + 1) (pureHilbert T (Fin.cons h g)) =
    HilbertSymmetrization.projection T (n + 1)
      (pureHilbert T ((Fin.cons h g) ∘ finRotate (n + 1)))
  rw [← permute_pureHilbert T (finRotate (n + 1)) (Fin.cons h g), projection_permute]

end BCCK.WienerCreationSymmetry
