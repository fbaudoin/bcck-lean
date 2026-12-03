module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Algebra.BigOperators.Pi

/-! # Conventional coordinate growth controls the actual Frechet derivative

Finite coordinate partial derivatives with polynomial growth give a genuine
polynomial operator-norm bound. The source smooth class is not strengthened
by assuming this stronger-looking operator bound independently.
-/

@[expose] public section
open scoped BigOperators ContDiff
noncomputable section
namespace BCCK.GaussianCylinderGrowth

/-- Actual finite-coordinate evaluations bound the full derivative operator norm. -/
theorem norm_le_sum_coordinates (n : ℕ) (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))
  intro v
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  calc
    _ ≤ ∑ i, ‖L (v i • Pi.single i 1)‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ * ‖L (Pi.single i 1)‖ := by simp only [map_smul, norm_smul]
    _ ≤ ∑ i, ‖v‖ * ‖L (Pi.single i 1)‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Actual Frechet differentiability identifies the ordinary coordinate partial derivative. -/
theorem lineDeriv_eq (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (L z) z) (z : Fin n → ℝ) (i : Fin n) :
    lineDeriv ℝ f z (Pi.single i 1) = L z (Pi.single i 1) :=
  ((hf z).hasLineDerivAt _).lineDeriv

/-- Individual conventional polynomial partial-growth bounds give an ACTUAL
uniform polynomial operator-norm bound, including the empty coordinate family. -/
theorem exists_operator_growth (n : ℕ) (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hg : ∀ i : Fin n, ∃ (C : ℝ) (k : ℕ),
      ∀ z, ‖L z (Pi.single i 1)‖ ≤ C * (1 + ‖z‖) ^ k) :
    ∃ (C : ℝ) (k : ℕ), ∀ z, ‖L z‖ ≤ C * (1 + ‖z‖) ^ k := by
  classical
  choose C k hb using hg
  let K := Finset.univ.sup k
  have hC (i : Fin n) : 0 ≤ C i := (norm_nonneg (L 0 (Pi.single i 1))).trans
    (by simpa using hb i 0)
  refine ⟨∑ i, C i, K, fun z ↦ ?_⟩
  calc
    ‖L z‖ ≤ ∑ i, ‖L z (Pi.single i 1)‖ := norm_le_sum_coordinates n (L z)
    _ ≤ ∑ i, C i * (1 + ‖z‖) ^ K := by
      apply Finset.sum_le_sum
      intro i _
      apply (hb i z).trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg z])
          (Finset.le_sup (f := k) (Finset.mem_univ i))) (hC i)
    _ = _ := by rw [Finset.sum_mul]

/-- Conventional C-infinity coordinate-partial polynomial growth discharges the
operator-norm growth required by original Gaussian integration by parts. -/
theorem smooth_exists_operator_growth (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hg : ∀ i : Fin n, ∃ (C : ℝ) (k : ℕ),
      ∀ z, ‖lineDeriv ℝ f z (Pi.single i 1)‖ ≤ C * (1 + ‖z‖) ^ k) :
    ∃ (C : ℝ) (k : ℕ), ∀ z, ‖fderiv ℝ f z‖ ≤ C * (1 + ‖z‖) ^ k := by
  apply exists_operator_growth n (fderiv ℝ f)
  intro i
  obtain ⟨C, k, hb⟩ := hg i
  refine ⟨C, k, fun z ↦ ?_⟩
  rw [← lineDeriv_eq n f (fderiv ℝ f)
    (fun z ↦ (hf.differentiable (by simp) z).hasFDerivAt) z i]
  exact hb z

end BCCK.GaussianCylinderGrowth
