module
public import BCCK.BinaryTensorCoefficients
public import BCCK.SymmetricBinaryTapes

/-! # Mixed symmetric coefficients retain the exact binomial count of packed tapes -/

@[expose] public section
open Finset UniformSpace
open scoped TensorProduct BigOperators
noncomputable section
namespace BCCK.BinaryTensorPacked
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The genuine coefficient contains precisely one packed symmetric tensor per binary slot choice. -/
theorem coefficient_add (n m : ℕ) (u v : H) :
    BinaryTensorCoefficients.coefficient (n+m) u v n =
      (((n+m).choose n : ℕ) : ℝ) • HilbertSymmetrization.projection H (n+m)
        (pureHilbert H (Fin.append (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v))) := by
  unfold BinaryTensorCoefficients.coefficient
  let w := HilbertSymmetrization.projection H (n+m)
    (pureHilbert H (Fin.append (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)))
  calc
    _ = ∑ _ ∈ (univ : Finset (Fin (n+m))).powersetCard n, w := by
      apply Finset.sum_congr rfl
      intro s hs
      apply Subtype.ext
      change (HilbertSymmetrization.projection H (n+m)
        (pureHilbert H (s.piecewise (fun _ ↦ u) (fun _ ↦ v)))).val = w.val
      simpa only [w,HilbertSymmetrization.projection_pure] using
        SymmetricBinaryTapes.sym_packed n m u v s (Finset.mem_powersetCard.mp hs).2
    _ = _ := by
      rw [Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]

/-- The factorial conversion is exactly the original binomial normalization. -/
theorem factorial_coefficient (n m : ℕ) :
    (((n+m).factorial : ℝ)⁻¹) * ((n+m).choose n : ℝ) =
      (n.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹ := by
  have h : ((n+m).choose n : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ) =
      ((n+m).factorial : ℝ) := by
    have hn := Nat.choose_mul_factorial_mul_factorial (n := n+m) (k := n) (by omega)
    rw [Nat.add_sub_cancel_left] at hn
    exact_mod_cast hn
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n+m))]
  exact h

end BCCK.BinaryTensorPacked
