module
public import BCCK.HilbertSymmetrization
public import PAM.TensorCompletion
public import Mathlib.GroupTheory.Perm.Fin

/-! # Actual tail symmetrization of original completed Hilbert tensor powers

Only permutations fixing the retained first slot are averaged. Full symmetric
source kernels are fixed by this genuine tail average; unrestricted tensors
need not be fixed, since antisymmetric tails may have nonzero norm.
-/

@[expose] public section
open UniformSpace
open scoped TensorProduct BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WienerTailSymmetry
open PAM.OrderedWienerTensor
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extend an actual tail permutation while fixing the retained original slot zero. -/
def tailPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

/-- The retained slot is literally fixed. -/
theorem tailPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : tailPerm σ 0 = 0 := by
  simp only [tailPerm, Equiv.Perm.decomposeFin_symm_apply_zero]

/-- Every original tail slot is permuted by its original permutation. -/
theorem tailPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    tailPerm σ i.succ = (σ i).succ := by
  simp only [tailPerm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]

/-- Genuine fixed-first-slot average on the original completed tensor power. -/
def average (n : ℕ) : HilbertPower H (n + 1) →L[ℝ] HilbertPower H (n + 1) :=
  (n.factorial : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), (permute H (tailPerm σ)).toContinuousLinearMap

/-- Every full symmetric source kernel is fixed without an additional tail-symmetry premise. -/
theorem average_symmetric (n : ℕ) (f : SymmetricPower H (n + 1)) : average H n f = f := by
  classical
  simp only [WienerTailSymmetry.average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  have hs : (∑ σ : Equiv.Perm (Fin n), permute H (tailPerm σ)
      (f : HilbertPower H (n + 1))) = ∑ _σ : Equiv.Perm (Fin n),
        (f : HilbertPower H (n + 1)) :=
    Finset.sum_congr rfl (fun σ _ ↦ f.property (tailPerm σ))
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [inv_mul_cancel₀ hn, one_smul]

/-- The genuine right-factor completion equivalence with the recursive source power as domain. -/
def split (n : ℕ) : HilbertPower H (n + 1) ≃ₗᵢ[ℝ]
    Completion (H ⊗[ℝ] HilbertPower H n) :=
  PAM.TensorCompletion.right (E := H) (F := Power H n)

/-- The coordinate equivalence recovers the literal first/tail tensor decomposition. -/
theorem split_pure (n : ℕ) (h : Fin (n + 1) → H) :
    split H n (pureHilbert H h) =
      ((h 0 ⊗ₜ[ℝ] pureHilbert H (fun i ↦ h i.succ) : H ⊗[ℝ] HilbertPower H n) :
        Completion (H ⊗[ℝ] HilbertPower H n)) :=
  PAM.TensorCompletion.rightMap_tmul _ _

/-- Genuine tail average after the actual right-factor completion equivalence. -/
def rightAverage (n : ℕ) : HilbertPower H (n + 1) →L[ℝ]
    Completion (H ⊗[ℝ] HilbertPower H n) :=
  (TensorProduct.mapL (ContinuousLinearMap.id ℝ H)
    (PAM.OrderedWienerTensor.average H n)).completion.comp
      (split H n).toLinearIsometry.toContinuousLinearMap

/-- The actual right average retains its first original vector and averages its literal tail. -/
theorem rightAverage_pure (n : ℕ) (h : Fin (n + 1) → H) :
    rightAverage H n (pureHilbert H h) =
      (((h 0 ⊗ₜ[ℝ] PAM.OrderedWienerTensor.average H n
        (pureHilbert H (fun i ↦ h i.succ)) : H ⊗[ℝ] HilbertPower H n)) :
          Completion (H ⊗[ℝ] HilbertPower H n)) := by
  change (TensorProduct.mapL (ContinuousLinearMap.id ℝ H)
    (PAM.OrderedWienerTensor.average H n)).completion
      (PAM.TensorCompletion.rightMap
        ((h 0 ⊗ₜ[ℝ] pure H (fun i ↦ h i.succ) : H ⊗[ℝ] Power H n) :
          Completion (H ⊗[ℝ] Power H n))) = _
  rw [PAM.TensorCompletion.rightMap_tmul, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul, ContinuousLinearMap.id_apply]
  rfl

/-- Right-factor completion intertwines the literal fixed-slot permutation average. -/
theorem rightAverage_eq (n : ℕ) :
    rightAverage H n =
      (split H n).toLinearIsometry.toContinuousLinearMap.comp
        (average H n) := by
  classical
  apply continuousLinearMap_ext_pure H
  intro h
  rw [ContinuousLinearMap.comp_apply, rightAverage_pure]
  change _ = split H n (average H n (pureHilbert H h))
  simp only [average, smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_smul, map_sum, permute_pureHilbert, split_pure]
  simp only [PAM.OrderedWienerTensor.average, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, permute_pureHilbert,
    TensorProduct.tmul_smul, TensorProduct.tmul_sum, Completion.coe_smul]
  have hsum (v : Equiv.Perm (Fin n) → H ⊗[ℝ] HilbertPower H n) :
      ((∑ σ, v σ : H ⊗[ℝ] HilbertPower H n) : Completion (H ⊗[ℝ] HilbertPower H n)) =
        ∑ σ, (v σ : Completion (H ⊗[ℝ] HilbertPower H n)) :=
    map_sum (Completion.toComplₗᵢ : (H ⊗[ℝ] HilbertPower H n) →ₗᵢ[ℝ] _) v _
  rw [hsum]
  congr 1

/-- Full symmetry gives actual right-factor tail invariance on every completed source kernel. -/
theorem rightAverage_symmetric (n : ℕ) (f : SymmetricPower H (n + 1)) :
    rightAverage H n f = split H n f := by
  rw [rightAverage_eq, ContinuousLinearMap.comp_apply]
  change split H n (average H n f) = split H n f
  rw [average_symmetric]

end BCCK.WienerTailSymmetry
