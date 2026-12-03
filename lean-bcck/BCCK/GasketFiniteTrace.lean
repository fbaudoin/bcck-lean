module
public import BCCK.GasketEnergyLimit
public import PAM.GasketResistanceRenormalization
public import Mathlib.Tactic.Module

/-! Finite triangular-lattice coordinates are used only to parameterize the literal
contracted Euclidean cells. No infinite graph energy or dynamics is transported. -/
@[expose] public section
open scoped BigOperators
noncomputable section
namespace BCCK.GasketFiniteTrace
open GasketCompactSet GasketCellEnergy GasketEnergyLimit

/-- Physical coordinates at mesh2⁻ⁿ, with the exact source Euclidean vertices. -/
def embed (n : ℕ) (z : ℤ × ℤ) : Plane :=
  ((2:ℝ)^n)⁻¹ • ((z.1:ℝ) • vertex 1 + (z.2:ℝ) • vertex 2)

theorem embed_succ_base (n : ℕ) (z : ℤ × ℤ) :
    embed (n+1) z = map 0 (embed n z) := by
  unfold embed map
  simp only [vertex, Matrix.cons_val_zero, add_zero, pow_succ, mul_inv_rev]
  module

theorem embed_succ_first (n : ℕ) (z : ℤ × ℤ) :
    embed (n+1) (PAM.GasketStageGeometry.shift₁ n + z) = map 1 (embed n z) := by
  ext j
  fin_cases j <;>
    simp [embed, map, PAM.GasketStageGeometry.shift₁, PAM.GasketFiniteCells.e₁,
      vertex, pow_succ, mul_inv_rev] <;> field_simp; ring

theorem embed_succ_second (n : ℕ) (z : ℤ × ℤ) :
    embed (n+1) (PAM.GasketStageGeometry.shift₂ n + z) = map 2 (embed n z) := by
  ext j
  fin_cases j <;>
    simp [embed, map, PAM.GasketStageGeometry.shift₂, PAM.GasketFiniteCells.e₂,
      vertex, pow_succ, mul_inv_rev] <;> field_simp <;> ring

/-- Exact all-level finite-cell correspondence, before any finite variational theorem is reused. -/
theorem rawEnergy_eq_cellEnergy (n : ℕ) (f : Plane → ℝ) :
    rawEnergy n f = PAM.GasketHarmonicExtension.cellEnergy n (f ∘ embed n) := by
  induction n generalizing f with
  | zero =>
    simp [rawEnergy, boundaryEnergy, PAM.GasketHarmonicExtension.cellEnergy,
      PAM.GasketFiniteCells.cells, PAM.GasketFiniteCells.e₁, PAM.GasketFiniteCells.e₂,
      embed, vertex]
  | succ n ih =>
    rw [rawEnergy, PAM.GasketResistanceRenormalization.energy_succ]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ih,
      Function.comp_def]
    simp_rw [embed_succ_first n, embed_succ_second n, embed_succ_base n]
    exact (add_assoc _ _ _).symm


theorem embed_injective (n : ℕ) : Function.Injective (embed n) := by
  have hn : (2:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h₂ (z : ℤ × ℤ) : (2:ℝ)^n * 2 * (embed n z) 1 / Real.sqrt 3 = z.2 := by
    simp [embed, vertex]
    field_simp
  have h₁ (z : ℤ × ℤ) :
      (2:ℝ)^n * (embed n z) 0 - ((2:ℝ)^n * 2 * (embed n z) 1 / Real.sqrt 3) / 2 = z.1 := by
    simp [embed, vertex]
    field_simp
    ring
  intro z w he
  have he₁ := congrArg (fun x : Plane ↦
    (2:ℝ)^n * x 0 - ((2:ℝ)^n * 2 * x 1 / Real.sqrt 3) / 2) he
  have he₂ := congrArg (fun x : Plane ↦ (2:ℝ)^n * 2 * x 1 / Real.sqrt 3) he
  rw [h₁ z, h₁ w] at he₁
  rw [h₂ z, h₂ w] at he₂
  exact Prod.ext (Int.cast_injective he₁) (Int.cast_injective he₂)

theorem embed_zero (n : ℕ) : embed n 0 = vertex 0 := by simp [embed, vertex]

theorem embed_extreme₁ (n : ℕ) :
    embed n ((2^n : ℤ) • PAM.GasketFiniteCells.e₁) = vertex 1 := by
  simp [embed, PAM.GasketFiniteCells.e₁, ← mul_smul]

theorem embed_extreme₂ (n : ℕ) :
    embed n ((2^n : ℤ) • PAM.GasketFiniteCells.e₂) = vertex 2 := by
  simp [embed, PAM.GasketFiniteCells.e₂, ← mul_smul]

/-- Every finite literal Euclidean gasket stage has an actual boundary minimizer with exact
renormalized energy. No continuity or continuum finite-energy extension is claimed. -/
theorem exists_finite_minimizer (n : ℕ) (a b c : ℝ) :
    ∃ f : Plane → ℝ, f (vertex 0) = a ∧ f (vertex 1) = b ∧ f (vertex 2) = c ∧
      energy n f = PAM.GasketHarmonicExtension.boundaryEnergy a b c := by
  obtain ⟨g,hg,he⟩ := PAM.GasketResistanceRenormalization.exists_minimizer n a b c
  let f : Plane → ℝ := Function.extend (embed n) g (fun _ ↦ 0)
  have hf (z : ℤ × ℤ) : f (embed n z) = g z := (embed_injective n).extend_apply _ _ _
  have hf₀ : f (vertex 0) = a := by
    rw [← embed_zero n, hf]
    exact hg.1
  have hf₁ : f (vertex 1) = b := by
    rw [← embed_extreme₁ n, hf]
    exact hg.2.1
  have hf₂ : f (vertex 2) = c := by
    rw [← embed_extreme₂ n, hf]
    exact hg.2.2
  refine ⟨f,hf₀,hf₁,hf₂,?_⟩
  have hfg : f ∘ embed n = g := funext hf
  rw [energy, rawEnergy_eq_cellEnergy, hfg, he, ← mul_assoc, ← mul_pow]
  norm_num

end BCCK.GasketFiniteTrace
