module
public import BCCK.PureTensorBinary
public import PAM.OrderedWienerSymmetric

/-! # All binary tapes of the same cardinalities have the identical actual symmetric tensor -/

@[expose] public section
open Finset UniformSpace
open scoped TensorProduct BigOperators
noncomputable section
namespace BCCK.SymmetricBinaryTapes
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Literal symmetric averaging is unchanged by any actual reindexing of the paired slots. -/
theorem sym_comp {n : ℕ} (w : Fin n → H) (e : Equiv.Perm (Fin n)) : sym H (w ∘ e) = sym H w := by
  classical
  unfold sym
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun q ↦ pureHilbert H (w ∘ q))

/-- A binary tape with exactly n early slots is a permutation of the actual packed tape. -/
theorem sym_packed (n m : ℕ) (u v : H) (s : Finset (Fin (n+m))) (hs : s.card = n) :
    sym H (s.piecewise (fun _ ↦ u) (fun _ ↦ v)) =
      sym H (Fin.append (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)) := by
  classical
  have hn : Fintype.card {i : Fin (n+m) // i ∈ s} = n := (Fintype.card_coe s).trans hs
  have hm : Fintype.card {i : Fin (n+m) // i ∉ s} = m := by
    rw [Fintype.card_subtype_compl (fun i ↦ i ∈ s),Fintype.card_fin,hn,Nat.add_sub_cancel_left]
  let e₁ : Fin n ≃ {i : Fin (n+m) // i ∈ s} := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hn.symm)
  let e₂ : Fin m ≃ {i : Fin (n+m) // i ∉ s} := Fintype.equivOfCardEq ((Fintype.card_fin m).trans hm.symm)
  let e : Equiv.Perm (Fin (n+m)) := finSumFinEquiv.symm.trans
    ((e₁.sumCongr e₂).trans (Equiv.sumCompl (fun i ↦ i ∈ s)))
  let w := s.piecewise (fun _ ↦ u) (fun _ ↦ v)
  have he : w ∘ e = Fin.append (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Function.comp_apply,Fin.append_left]
      have h : e (Fin.castAdd m j) = (e₁ j).val := by
        simp [e,finSumFinEquiv_symm_apply_castAdd]
      rw [h]
      exact piecewise_eq_of_mem s _ _ (e₁ j).property
    · rw [Function.comp_apply,Fin.append_right]
      have h : e (Fin.natAdd n j) = (e₂ j).val := by
        simp [e,finSumFinEquiv_symm_apply_natAdd]
      rw [h]
      exact piecewise_eq_of_notMem s _ _ (e₂ j).property
  rw [← he]
  exact (sym_comp w e).symm

end BCCK.SymmetricBinaryTapes
