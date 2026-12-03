module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Covariance entry bounds

This module formalizes `eq:covariance-bound` in `paper/main.tex`. Positive semidefiniteness
is stated on every finite subset, exactly as in the manuscript. Symmetry is a separate
hypothesis. The vertex type is arbitrary, and the diagonal supremum may be infinite.
-/

@[expose] public section

open scoped BigOperators

namespace PAM.Covariance

variable {V : Type*} {Λ : V → V → ℝ}

/-- Nonnegativity of the kernel's quadratic form on every finite subset.
Symmetry is not included in this predicate and must be assumed separately. -/
def IsPositiveSemidefinite (Λ : V → V → ℝ) : Prop :=
  ∀ (s : Finset V) (a : V → ℝ), 0 ≤ ∑ x ∈ s, ∑ y ∈ s, a x * a y * Λ x y

/-- Each diagonal entry of a positive semidefinite real kernel is nonnegative. -/
theorem diag_nonneg (hΛ : IsPositiveSemidefinite Λ) (x : V) : 0 ≤ Λ x x := by
  classical
  simpa using hΛ {x} (fun _ ↦ 1)

/-- The squared entry bound, including equal vertices and zero diagonal entries. -/
theorem entry_sq_le (hΛ : IsPositiveSemidefinite Λ)
    (hsymm : ∀ x y, Λ x y = Λ y x) (x y : V) : (Λ x y) ^ 2 ≤ Λ x x * Λ y y := by
  classical
  obtain rfl | hxy := eq_or_ne x y
  · exact le_of_eq (pow_two _)
  · have hquad : ∀ t : ℝ, 0 ≤ Λ x x * (t * t) + (2 * Λ x y) * t + Λ y y := by
      intro t
      have h := hΛ {x, y} (fun z ↦ if z = x then t else 1)
      simp [hxy, hxy.symm, hsymm y x] at h
      nlinarith only [h]
    have hd := discrim_le_zero hquad
    dsimp [discrim] at hd
    nlinarith only [hd]

/-- The real-valued first inequality in manuscript equation `eq:covariance-bound`. -/
theorem abs_entry_le_sqrt (hΛ : IsPositiveSemidefinite Λ)
    (hsymm : ∀ x y, Λ x y = Λ y x) (x y : V) :
    |Λ x y| ≤ Real.sqrt (Λ x x * Λ y y) := by
  exact Real.abs_le_sqrt (entry_sq_le hΛ hsymm x y)

/-- The manuscript's diagonal supremum in the extended nonnegative reals.
For positive semidefinite kernels all diagonals are nonnegative, so `ofReal` loses no information.
This definition permits an unbounded diagonal and hence the value `∞`. -/
noncomputable def diagonalBound (Λ : V → V → ℝ) : ENNReal :=
  ⨆ x, ENNReal.ofReal (Λ x x)

/-- The second inequality in `eq:covariance-bound`, preserving a possibly infinite supremum. -/
theorem sqrt_entry_le_diagonalBound (hΛ : IsPositiveSemidefinite Λ) (x y : V) :
    ENNReal.ofReal (Real.sqrt (Λ x x * Λ y y)) ≤ diagonalBound Λ := by
  have hx := diag_nonneg hΛ x
  have hy := diag_nonneg hΛ y
  have hm : 0 ≤ max (Λ x x) (Λ y y) := hx.trans (le_max_left _ _)
  have hp : Λ x x * Λ y y ≤ (max (Λ x x) (Λ y y)) ^ 2 := by
    simpa only [pow_two] using
      mul_le_mul (le_max_left (Λ x x) (Λ y y)) (le_max_right (Λ x x) (Λ y y)) hy hm
  have hs := Real.sqrt_le_iff.mpr ⟨hm, hp⟩
  calc
    ENNReal.ofReal (Real.sqrt (Λ x x * Λ y y)) ≤
        ENNReal.ofReal (max (Λ x x) (Λ y y)) := ENNReal.ofReal_le_ofReal hs
    _ = max (ENNReal.ofReal (Λ x x)) (ENNReal.ofReal (Λ y y)) := ENNReal.ofReal_max _ _
    _ ≤ diagonalBound Λ := max_le (le_iSup (fun z ↦ ENNReal.ofReal (Λ z z)) x)
      (le_iSup (fun z ↦ ENNReal.ofReal (Λ z z)) y)

/-- Both inequalities of `eq:covariance-bound`: the first in `ℝ`, the second in `ℝ≥0∞`. -/
theorem covariance_entry_bound (hΛ : IsPositiveSemidefinite Λ)
    (hsymm : ∀ x y, Λ x y = Λ y x) (x y : V) :
    |Λ x y| ≤ Real.sqrt (Λ x x * Λ y y) ∧
      ENNReal.ofReal (Real.sqrt (Λ x x * Λ y y)) ≤ diagonalBound Λ := by
  exact ⟨abs_entry_le_sqrt hΛ hsymm x y, sqrt_entry_le_diagonalBound hΛ x y⟩

end PAM.Covariance
