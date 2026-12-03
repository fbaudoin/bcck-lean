module

public import PAM.SpatialCovarianceHilbert

/-!
# Finite real bounds derived from the extended covariance supremum

The diagonal supremum stays in `ℝ≥0∞`. Its finiteness justifies conversion to
the finite real constant used in stochastic estimates. Signed off-diagonal
covariances and the original full masses are retained.
-/

@[expose] public section

open scoped BigOperators

namespace PAM.Covariance

variable {V : Type*} {Λ : V → V → ℝ}

/-- Finiteness permits recovering the original extended supremum from its real value. -/
theorem ofReal_toReal_diagonalBound (hfin : diagonalBound Λ < ⊤) :
    ENNReal.ofReal (diagonalBound Λ).toReal = diagonalBound Λ :=
  ENNReal.ofReal_toReal hfin.ne

/-- The finite real diagonal bound is nonnegative, including an empty vertex type. -/
theorem toReal_diagonalBound_nonneg : 0 ≤ (diagonalBound Λ).toReal :=
  ENNReal.toReal_nonneg

/-- Every physical diagonal is bounded by the real value of the proved finite supremum. -/
theorem diag_le_toReal_diagonalBound (hfin : diagonalBound Λ < ⊤) (x : V) :
    Λ x x ≤ (diagonalBound Λ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    (le_iSup (fun y ↦ ENNReal.ofReal (Λ y y)) x)

/-- The square-root covariance bound remains valid as a finite real bound. -/
theorem sqrt_entry_le_toReal_diagonalBound (hpos : IsPositiveSemidefinite Λ)
    (hfin : diagonalBound Λ < ⊤) (x y : V) :
    Real.sqrt (Λ x x * Λ y y) ≤ (diagonalBound Λ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (sqrt_entry_le_diagonalBound hpos x y)

/-- The finite real bound controls signed covariance entries by their absolute values. -/
theorem abs_entry_le_toReal_diagonalBound (hpos : IsPositiveSemidefinite Λ)
    (hsym : ∀ x y, Λ x y = Λ y x) (hfin : diagonalBound Λ < ⊤) (x y : V) :
    |Λ x y| ≤ (diagonalBound Λ).toReal :=
  (abs_entry_le_sqrt hpos hsym x y).trans
    (sqrt_entry_le_toReal_diagonalBound hpos hfin x y)

/-- A finite signed covariance form is controlled by the square of the absolute
coefficient sum. No pointwise sign condition is imposed on the covariance. -/
theorem abs_quadraticForm_le (F : Finset V) (a : V → ℝ) (L : ℝ)
    (hentry : ∀ x y, |Λ x y| ≤ L) :
    |∑ x ∈ F, ∑ y ∈ F, a x * a y * Λ x y| ≤ L * (∑ x ∈ F, |a x|) ^ 2 := by
  calc
    |∑ x ∈ F, ∑ y ∈ F, a x * a y * Λ x y| ≤
        ∑ x ∈ F, ∑ y ∈ F, |a x * a y * Λ x y| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x ∈ F, ∑ y ∈ F, (|a x| * |a y|) * L := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hentry x y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = L * (∑ x ∈ F, |a x|) ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, pow_two]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring

/-- The positive quadratic form is bounded without discarding covariance signs. -/
theorem quadraticForm_le (F : Finset V) (a : V → ℝ) (L : ℝ)
    (hentry : ∀ x y, |Λ x y| ≤ L) :
    (∑ x ∈ F, ∑ y ∈ F, a x * a y * Λ x y) ≤ L * (∑ x ∈ F, |a x|) ^ 2 :=
  (le_abs_self _).trans (abs_quadraticForm_le F a L hentry)

end PAM.Covariance

namespace PAM.SpatialCovarianceHilbert

variable {V : Type*}

/-- The finite spatial Hilbert energy has an absolute mass-weighted bound.
This is an estimate on physical finite vectors, with no evaluations of quotient classes. -/
theorem norm_embed_sq_le (D : Geometry V) (f : Finite D) (L : ℝ)
    (hentry : ∀ x y, |D.covariance x y| ≤ L) :
    ‖embed D f‖ ^ 2 ≤
      L * (∑ x ∈ (physical D f).support, |physical D f x * D.mass x|) ^ 2 := by
  rw [norm_embed_sq]
  have h := Covariance.quadraticForm_le (physical D f).support
    (fun x ↦ physical D f x * D.mass x) L hentry
  convert h using 1
  simp only [pairing, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- The extended diagonal's proved finiteness supplies the physical Hilbert energy bound. -/
theorem norm_embed_sq_le_diagonalBound (D : Geometry V) (f : Finite D)
    (hfin : Covariance.diagonalBound D.covariance < ⊤) :
    ‖embed D f‖ ^ 2 ≤ (Covariance.diagonalBound D.covariance).toReal *
      (∑ x ∈ (physical D f).support, |physical D f x * D.mass x|) ^ 2 :=
  norm_embed_sq_le D f _
    (Covariance.abs_entry_le_toReal_diagonalBound D.positive D.symmetric hfin)

end PAM.SpatialCovarianceHilbert
