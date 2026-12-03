module

public import PAM.GasketResistanceRenormalization

/-! # Actual two-electrode energies on finite gasket stages

The third corner is free, rather than wired to one of the electrodes. The
minimum over all actual potentials has conductance (3/2)(3/5)^n and resistance
(2/3)(5/3)^n. This is finite-stage information, not an infinite resistance bound.
-/

@[expose] public section
open scoped Classical
noncomputable section
namespace PAM.GasketFiniteResistance
open GasketFiniteCells GasketHarmonicExtension GasketResistanceRenormalization

/-- The free corner's entire energy excess is a genuine nonnegative square. -/
theorem boundary_square (a b c : ℝ) :
    boundaryEnergy a b c = (3 / 2 : ℝ) * (a - b) ^ 2 + 2 * (c - (a + b) / 2) ^ 2 := by
  unfold boundaryEnergy
  ring

/-- Optimizing the third corner keeps precisely the two prescribed electrode values. -/
theorem boundary_lower (a b c : ℝ) :
    (3 / 2 : ℝ) * (a - b) ^ 2 ≤ boundaryEnergy a b c := by
  rw [boundary_square]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Every genuine stage potential satisfies the exact two-electrode lower bound. -/
theorem energy_lower (n : ℕ) (a b : ℝ) (f : Point → ℝ)
    (ha : f 0 = a) (hb : f ((2 ^ n : ℤ) • e₁) = b) :
    (3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n * (a - b) ^ 2 ≤ orderedEnergy n f := by
  have h := all_stage_lower n a b (f ((2 ^ n : ℤ) • e₂)) f ⟨ha, hb, rfl⟩
  calc
    _ = (3 / 5 : ℝ) ^ n * ((3 / 2 : ℝ) * (a - b) ^ 2) := by ring
    _ ≤ (3 / 5 : ℝ) ^ n * boundaryEnergy a b (f ((2 ^ n : ℤ) • e₂)) :=
      mul_le_mul_of_nonneg_left (boundary_lower _ _ _) (by positivity)
    _ ≤ _ := h

/-- The exact two-electrode minimum is attained by a genuine stage potential. -/
theorem exists_minimizer_pair (n : ℕ) (a b : ℝ) :
    ∃ f : Point → ℝ, f 0 = a ∧ f ((2 ^ n : ℤ) • e₁) = b ∧
      orderedEnergy n f = (3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n * (a - b) ^ 2 := by
  obtain ⟨f, hf, he⟩ := exists_minimizer n a b ((a + b) / 2)
  refine ⟨f, hf.1, hf.2.1, ?_⟩
  rw [orderedEnergy_eq_cellEnergy, he, boundary_square]
  ring

/-- The actual variational energy with the third corner and all other vertices free. -/
def pairEnergy (n : ℕ) (a b : ℝ) : ℝ :=
  sInf {E | ∃ f : Point → ℝ, f 0 = a ∧ f ((2 ^ n : ℤ) • e₁) = b ∧ orderedEnergy n f = E}

/-- The variational infimum equals the attained physical two-electrode energy. -/
theorem pairEnergy_eq (n : ℕ) (a b : ℝ) :
    pairEnergy n a b = (3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n * (a - b) ^ 2 := by
  let S : Set ℝ := {E | ∃ f : Point → ℝ,
    f 0 = a ∧ f ((2 ^ n : ℤ) • e₁) = b ∧ orderedEnergy n f = E}
  obtain ⟨f, ha, hb, he⟩ := exists_minimizer_pair n a b
  have hm : (3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n * (a - b) ^ 2 ∈ S := ⟨f, ha, hb, he⟩
  have hl : ∀ E ∈ S, (3 / 2 : ℝ) * (3 / 5 : ℝ) ^ n * (a - b) ^ 2 ≤ E := by
    rintro E ⟨g, hga, hgb, rfl⟩
    exact energy_lower n a b g hga hgb
  exact le_antisymm (csInf_le ⟨_, hl⟩ hm) (le_csInf ⟨_, hm⟩ hl)

/-- The actual unit-voltage stage conductance is strictly positive. -/
theorem pairEnergy_unit_pos (n : ℕ) : 0 < pairEnergy n 0 1 := by
  rw [pairEnergy_eq]
  positivity

/-- Finite-stage resistance is inverse conductance with the third corner free. -/
def pairResistance (n : ℕ) : ℝ := (pairEnergy n 0 1)⁻¹

/-- Exact original unit-network corner resistance on every finite stage. -/
theorem pairResistance_eq (n : ℕ) :
    pairResistance n = (2 / 3 : ℝ) * (5 / 3 : ℝ) ^ n := by
  rw [pairResistance, pairEnergy_eq]
  norm_num
  simp [← inv_pow, mul_comm]

end PAM.GasketFiniteResistance
