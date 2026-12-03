module

public import PAM.OrderedWienerTensor
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Continuous multilinearity of actual Hilbert pure tensors

These maps retain the actual tensor norm and supply finite tensor expansions
for deterministic coordinate approximations.
-/

@[expose] public section
open scoped TensorProduct BigOperators
noncomputable section
namespace PAM.OrderedWienerTensor
universe u
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The recursive head/tail form of a positive-order pure tensor. -/
theorem pure_succ {n : ℕ} (h : Fin (n + 1) → H) :
    pure H h = h 0 ⊗ₜ[ℝ] pure H (Fin.tail h) := rfl

/-- Additivity in each slot of the actual algebraic tensor power. -/
theorem pure_update_add {n : ℕ} (h : Fin n → H) (i : Fin n) (x y : H) :
    pure H (Function.update h i (x + y)) =
      pure H (Function.update h i x) + pure H (Function.update h i y) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [pure_succ, Function.update_self, Fin.tail_update_zero, TensorProduct.add_tmul]
      rfl
    · simp only [pure_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih, TensorProduct.tmul_add]
      rfl

/-- Homogeneity in each slot of the actual algebraic tensor power. -/
theorem pure_update_smul {n : ℕ} (h : Fin n → H) (i : Fin n) (r : ℝ) (x : H) :
    pure H (Function.update h i (r • x)) = r • pure H (Function.update h i x) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [pure_succ, Function.update_self, Fin.tail_update_zero]
      exact (TensorProduct.smul_tmul' (R := ℝ) r x (pure H (Fin.tail h))).symm
    · simp only [pure_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Fin.tail_update_succ, ih, TensorProduct.tmul_smul]
      rfl

/-- The actual algebraic pure tensor is multilinear in its deterministic slots. -/
def pureMultilinear (n : ℕ) : MultilinearMap ℝ (fun _ : Fin n ↦ H) (Power H n) where
  toFun := pure H
  map_update_add' := by
    intro d h i x y
    have hd : d = instDecidableEqFin n := Subsingleton.elim _ _
    subst d
    exact pure_update_add H h i x y
  map_update_smul' := by
    intro d h i r x
    have hd : d = instDecidableEqFin n := Subsingleton.elim _ _
    subst d
    exact pure_update_smul H h i r x

/-- Exact pure-tensor norm in the unscaled algebraic Hilbert tensor product. -/
theorem norm_pure {n : ℕ} (h : Fin n → H) : ‖pure H h‖ = ∏ i, ‖h i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))).mp
  rw [← real_inner_self_eq_norm_sq, inner_pure]
  simp only [real_inner_self_eq_norm_sq, Finset.prod_pow]

/-- The algebraic pure tensor is jointly continuous and multilinear. -/
def pureContinuousMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ H) (Power H n) :=
  (pureMultilinear H n).mkContinuous 1 (fun h ↦ by
    change ‖pure H h‖ ≤ 1 * ∏ i, ‖h i‖
    rw [norm_pure, one_mul])

/-- Joint continuity of the literal pure tensor in the actual Hilbert completion. -/
theorem continuous_pureHilbert (n : ℕ) : Continuous (pureHilbert H (n := n)) :=
  (UniformSpace.Completion.continuous_coe _).comp (pureContinuousMultilinear H n).cont

/-- Expanding finite sums in all slots is an actual algebraic tensor equality. -/
theorem pure_sum {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (x : ∀ i, α i → H) :
    pure H (fun i ↦ ∑ j, x i j) = ∑ a : ∀ i, α i, pure H (fun i ↦ x i (a i)) :=
  (pureMultilinear H n).map_sum x

/-- The finite tensor expansion persists in the unchanged completed Hilbert norm. -/
theorem pureHilbert_sum {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (x : ∀ i, α i → H) :
    pureHilbert H (fun i ↦ ∑ j, x i j) =
      ∑ a : ∀ i, α i, pureHilbert H (fun i ↦ x i (a i)) := by
  rw [pureHilbert, pure_sum]
  exact map_sum (UniformSpace.Completion.toComplₗᵢ : Power H n →ₗᵢ[ℝ] HilbertPower H n) _ _

end PAM.OrderedWienerTensor
