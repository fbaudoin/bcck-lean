module
public import BCCK.CompletedTensorAppend
public import BCCK.HilbertSymmetrization
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact absorption of the two block averages by the full permutation average -/

@[expose] public section
open UniformSpace Finset
open scoped TensorProduct
noncomputable section
namespace BCCK.AppendSymmetry
open PAM.OrderedWienerTensor

/-- Actual permutation taking the prefix and suffix independently. -/
def block {n m : ℕ} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (n+m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr p q).trans finSumFinEquiv)

theorem block_left {n m : ℕ} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (i : Fin n) :
    block p q (i.castAdd m) = (p i).castAdd m := by
  simp only [block,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left]

theorem block_right {n m : ℕ} (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m)) (i : Fin m) :
    block p q (i.natAdd n) = (q i).natAdd n := by
  simp only [block,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply,Sum.map_inr,finSumFinEquiv_apply_right]

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Literal completed append commutes with any actual independent block permutations. -/
theorem append_permute (n m : ℕ) (p : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin m))
    (u : HilbertPower H n) (v : HilbertPower H m) :
    CompletedTensorAppend.append H n m (permute H p u) (permute H q v) =
      permute H (block p q) (CompletedTensorAppend.append H n m u v) := by
  let B := CompletedTensorAppend.bilinear H n m
  let R := (permute H (block p q)).toContinuousLinearMap
  have h (f : Fin n → H) (g : Fin m → H) :
      B (permute H p (pureHilbert H f)) (permute H q (pureHilbert H g)) =
        R (B (pureHilbert H f) (pureHilbert H g)) := by
    simp only [B,R,CompletedTensorAppend.bilinear_apply,LinearIsometry.coe_toContinuousLinearMap,
      permute_pureHilbert,CompletedTensorAppend.append_pure]
    congr 1
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [Function.comp_apply,Fin.append_left,Fin.append_right,block_left,block_right]
  have hpure (f : Fin n → H) (v : HilbertPower H m) :
      B (permute H p (pureHilbert H f)) (permute H q v) = R (B (pureHilbert H f) v) := by
    have he := continuousLinearMap_ext_pure H
      ((B (permute H p (pureHilbert H f))).comp (permute H q).toContinuousLinearMap)
      (R.comp (B (pureHilbert H f))) (h f)
    exact congrArg (fun F ↦ F v) he
  have he := continuousLinearMap_ext_pure H
    ((B.flip (permute H q v)).comp (permute H p).toContinuousLinearMap)
    (R.comp (B.flip v)) (fun f ↦ hpure f v)
  exact congrArg (fun F ↦ F u) he

/-- The original full average is invariant under permuting its input slots. -/
theorem average_permute (n : ℕ) (p : Equiv.Perm (Fin n)) (u : HilbertPower H n) :
    average H n (permute H p u) = average H n u := by
  simp only [average,smul_apply,sum_apply,
    LinearIsometry.coe_toContinuousLinearMap,permute_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q ↦ permute H q u)

/-- Full symmetrization removes the redundant block average on the first factor. -/
theorem average_append_left (n m : ℕ) (u : HilbertPower H n) (v : HilbertPower H m) :
    average H (n+m) (CompletedTensorAppend.append H n m (average H n u) v) =
      average H (n+m) (CompletedTensorAppend.append H n m u v) := by
  let B := (average H (n+m)).comp ((CompletedTensorAppend.bilinear H n m).flip v)
  change B (average H n u) = B u
  have h (p : Equiv.Perm (Fin n)) : B (permute H p u) = B u := by
    change average H (n+m) (CompletedTensorAppend.append H n m (permute H p u) v) = _
    have hperm := append_permute H n m p 1 u v
    rw [permute_one] at hperm
    rw [hperm,average_permute]
    rfl
  simp only [average,smul_apply,sum_apply,
    LinearIsometry.coe_toContinuousLinearMap,map_smul,map_sum,h,Finset.sum_const,
    Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

/-- Full symmetrization removes the redundant block average on the second factor. -/
theorem average_append_right (n m : ℕ) (u : HilbertPower H n) (v : HilbertPower H m) :
    average H (n+m) (CompletedTensorAppend.append H n m u (average H m v)) =
      average H (n+m) (CompletedTensorAppend.append H n m u v) := by
  let B := (average H (n+m)).comp ((CompletedTensorAppend.bilinear H n m) u)
  change B (average H m v) = B v
  have h (q : Equiv.Perm (Fin m)) : B (permute H q v) = B v := by
    change average H (n+m) (CompletedTensorAppend.append H n m u (permute H q v)) = _
    have hperm := append_permute H n m 1 q u v
    rw [permute_one] at hperm
    rw [hperm,average_permute]
    rfl
  simp only [average,smul_apply,sum_apply,
    LinearIsometry.coe_toContinuousLinearMap,map_smul,map_sum,h,Finset.sum_const,
    Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

/-- The actual full projection after append is unchanged by either completed block average. -/
theorem projection_append (n m : ℕ) (u : HilbertPower H n) (v : HilbertPower H m) :
    HilbertSymmetrization.projection H (n+m)
      (CompletedTensorAppend.append H n m (average H n u) (average H m v)) =
    HilbertSymmetrization.projection H (n+m) (CompletedTensorAppend.append H n m u v) := by
  apply Subtype.ext
  simp only [HilbertSymmetrization.coe_projection,average_append_left,average_append_right]
end BCCK.AppendSymmetry
