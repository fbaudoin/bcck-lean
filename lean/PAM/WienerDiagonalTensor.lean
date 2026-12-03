module

public import PAM.OrderedWienerCompatibility

/-!
# Pure diagonal tensors in the existing standard symmetric Hilbert powers

The diagonal tensor is unscaled. Factorial normalization is placed in the
multiple-integral coefficient, not in the underlying Hilbert norm.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace PAM.WienerDiagonalTensor

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unscaled pure diagonal tensor in the original closed symmetric power. -/
def diagonal (n : ℕ) (h : H) : OrderedWienerTensor.SymmetricPower H n :=
  OrderedWienerCompatibility.symmetricPure H (fun _ : Fin n ↦ h)

/-- Symmetrization fixes a repeated pure vector with no extra factorial. -/
theorem val_diagonal (n : ℕ) (h : H) :
    (diagonal H n h).val = OrderedWienerTensor.pureHilbert H (fun _ : Fin n ↦ h) := by
  change OrderedWienerTensor.sym H (fun _ : Fin n ↦ h) = _
  unfold OrderedWienerTensor.sym
  simp only [Function.comp_def, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity : (Nat.factorial n : ℝ) ≠ 0), one_smul]

/-- Exact signed pairing against an arbitrary symmetric pure tuple. -/
theorem inner_symmetricPure (n : ℕ) (h : H) (k : Fin n → H) :
    inner ℝ (diagonal H n h) (OrderedWienerCompatibility.symmetricPure H k) =
      ∏ i, inner ℝ h (k i) := by
  change inner ℝ (diagonal H n h).val (OrderedWienerTensor.sym H k) = _
  rw [val_diagonal, OrderedWienerTensor.sym, real_inner_smul_right, inner_sum]
  have he (p : Equiv.Perm (Fin n)) :
      inner ℝ (OrderedWienerTensor.pureHilbert H (fun _ : Fin n ↦ h))
        (OrderedWienerTensor.pureHilbert H (k ∘ p)) = ∏ i, inner ℝ h (k i) := by
    rw [OrderedWienerTensor.inner_pureHilbert]
    exact Equiv.prod_comp p (fun i ↦ inner ℝ h (k i))
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- The unscaled diagonal tensor has the exact original tensor norm. -/
theorem norm_diagonal_sq (n : ℕ) (h : H) : ‖diagonal H n h‖ ^ 2 = (‖h‖ ^ 2) ^ n := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_symmetricPure H n h (fun _ ↦ h)).trans (by
    simp only [real_inner_self_eq_norm_sq, Finset.prod_const, Finset.card_fin])

/-- The zeroth diagonal is the original scalar one, also for an empty Hilbert space. -/
theorem diagonal_zero (h : H) : diagonal H 0 h = OrderedWienerFull.scalarKernel H 1 := by
  apply Subtype.ext
  rw [val_diagonal]
  rfl

/-- Simultaneous scaling in all slots has exactly degree n. -/
theorem diagonal_smul (n : ℕ) (r : ℝ) (h : H) :
    diagonal H n (r • h) = r ^ n • diagonal H n h := by
  apply Subtype.ext
  change OrderedWienerTensor.sym H (fun _ : Fin n ↦ r • h) =
    r ^ n • OrderedWienerTensor.sym H (fun _ : Fin n ↦ h)
  have he := (OrderedWienerDensityTransfer.symMultilinear H n).map_smul_univ
    (fun _ : Fin n ↦ r) (fun _ : Fin n ↦ h)
  simpa only [OrderedWienerDensityTransfer.symMultilinear_apply,
    Finset.prod_const, Finset.card_fin] using he

/-- The actual symmetric diagonal tensor depends continuously on its vector. -/
theorem continuous_diagonal (n : ℕ) : Continuous (diagonal H n) := by
  apply Continuous.subtype_mk
  have hc := (OrderedWienerDensityTransfer.symMultilinear H n).cont.comp
    (continuous_pi (fun _ : Fin n ↦ continuous_id))
  convert hc using 1
  funext x
  exact (OrderedWienerDensityTransfer.symMultilinear_apply H n (fun _ ↦ x)).symm

/-- Exact unscaled pure-tensor norm, without a square or an added factorial. -/
theorem norm_diagonal (n : ℕ) (h : H) : ‖diagonal H n h‖ = ‖h‖ ^ n := by
  apply (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) n)).mp
  rw [norm_diagonal_sq, ← pow_mul, ← pow_mul, Nat.mul_comm 2 n]

end PAM.WienerDiagonalTensor
