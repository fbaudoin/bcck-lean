module
public import BCCK.GasketCompactSet
public import PAM.GasketHarmonicExtension

/-! Literal compact-gasket cells. Only the polynomial six-value PAM identities are reused;
no infinite graph, heat or continuum Dirichlet-form existence theorem is invoked. -/
@[expose] public section
open scoped BigOperators
noncomputable section
namespace BCCK.GasketCellEnergy
open GasketCompactSet

/-- The three old source vertices followed by the three actual shared midpoints. -/
def point : Fin 6 → Plane :=
  ![vertex 0, vertex 1, vertex 2, map 0 (vertex 1), map 0 (vertex 2), map 1 (vertex 2)]

theorem map_vertex_self (i : Fin 3) : map i (vertex i) = vertex i := by
  simp only [map, ← two_smul ℝ (vertex i), smul_smul]
  norm_num

theorem map_vertex_comm (i j : Fin 3) : map i (vertex j) = map j (vertex i) := by
  simp only [map, add_comm]

/-- The three edge energies of the original Euclidean boundary triangle. -/
def boundaryEnergy (f : Plane → ℝ) : ℝ :=
  PAM.GasketHarmonicExtension.boundaryEnergy (f (vertex 0)) (f (vertex 1)) (f (vertex 2))

/-- Each literal child triangle contributes its three unordered edges once. -/
def firstEnergy (f : Plane → ℝ) : ℝ :=
  ∑ i : Fin 3, boundaryEnergy (f ∘ map i)

/-- The physical first-stage cell sum is exactly the audited six-real-value polynomial. -/
theorem firstEnergy_six (f : Plane → ℝ) : firstEnergy f =
    PAM.GasketHarmonicExtension.sixEnergy (f (point 0)) (f (point 1)) (f (point 2))
      (f (point 3)) (f (point 4)) (f (point 5)) := by
  simp only [firstEnergy, Fin.sum_univ_succ, boundaryEnergy, Function.comp_apply]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.sum_univ_zero, add_zero, map_vertex_self]
  rw [map_vertex_comm 1 0, map_vertex_comm 2 0, map_vertex_comm 2 1]
  simp [point, PAM.GasketHarmonicExtension.sixEnergy, add_assoc]

/-- Exact original one-cell energy renormalization inequality. -/
theorem firstEnergy_lower (f : Plane → ℝ) :
    (3/5 : ℝ) * boundaryEnergy f ≤ firstEnergy f := by
  rw [firstEnergy_six]
  exact PAM.GasketHarmonicExtension.minimum _ _ _ _ _ _

/-- No repeated physical point is used to assign independent free midpoint data. -/
theorem point_injective : Function.Injective point := by
  intro i j hij
  have hx := congrArg (fun x : Plane ↦ x 0) hij
  have hy := congrArg (fun x : Plane ↦ x 1) hij
  fin_cases i <;> fin_cases j <;> solve
    | rfl
    | norm_num [point, vertex, map] at hx
    | norm_num [point, vertex, map] at hy
    | (norm_num [point, vertex, map] at hy
       nlinarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])


/-- Values on the six distinct literal vertices. -/
def valuesEnergy (v : Fin 6 → ℝ) : ℝ :=
  PAM.GasketHarmonicExtension.sixEnergy (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

def Boundary (v : Fin 6 → ℝ) (a b c : ℝ) : Prop := v 0 = a ∧ v 1 = b ∧ v 2 = c

/-- Actual harmonic midpoint values at01,02,12, in that order. -/
def harmonic (a b c : ℝ) : Fin 6 → ℝ :=
  ![a,b,c,PAM.GasketHarmonicExtension.midpoint₁ a b c,
    PAM.GasketHarmonicExtension.midpoint₂ a b c,
    PAM.GasketHarmonicExtension.midpoint₃ a b c]

theorem harmonic_boundary (a b c : ℝ) : Boundary (harmonic a b c) a b c := by
  simp [Boundary, harmonic]

theorem harmonic_energy (a b c : ℝ) : valuesEnergy (harmonic a b c) =
    (3/5 : ℝ) * PAM.GasketHarmonicExtension.boundaryEnergy a b c := by
  simp only [valuesEnergy, harmonic, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact PAM.GasketHarmonicExtension.minimizer_energy a b c

theorem values_lower (a b c : ℝ) (v : Fin 6 → ℝ) (hv : Boundary v a b c) :
    (3/5 : ℝ) * PAM.GasketHarmonicExtension.boundaryEnergy a b c ≤ valuesEnergy v := by
  rcases hv with ⟨h₀,h₁,h₂⟩
  simpa only [valuesEnergy, h₀, h₁, h₂] using
    PAM.GasketHarmonicExtension.minimum (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

theorem values_eq_harmonic (a b c : ℝ) (v : Fin 6 → ℝ) (hv : Boundary v a b c)
    (he : valuesEnergy v = (3/5 : ℝ) * PAM.GasketHarmonicExtension.boundaryEnergy a b c) :
    v = harmonic a b c := by
  rcases hv with ⟨h₀,h₁,h₂⟩
  have he' : PAM.GasketHarmonicExtension.sixEnergy a b c (v 3) (v 4) (v 5) =
      (3/5 : ℝ) * PAM.GasketHarmonicExtension.boundaryEnergy a b c := by
    simpa only [valuesEnergy, h₀, h₁, h₂] using he
  have hh := (PAM.GasketHarmonicExtension.equality_iff a b c (v 3) (v 4) (v 5)).mp he'
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

/-- Unique minimizer over all arbitrary real midpoint data, with the exact trace value. -/
theorem unique_minimizer (a b c : ℝ) : ∃! v : Fin 6 → ℝ,
    Boundary v a b c ∧ ∀ w, Boundary w a b c → valuesEnergy v ≤ valuesEnergy w := by
  refine ⟨harmonic a b c, ⟨harmonic_boundary a b c, ?_⟩, ?_⟩
  · intro w hw
    rw [harmonic_energy]
    exact values_lower a b c w hw
  · intro v hv
    apply values_eq_harmonic a b c v hv.1
    apply le_antisymm
    · simpa only [harmonic_energy] using hv.2 (harmonic a b c) (harmonic_boundary a b c)
    · exact values_lower a b c v hv.1

end BCCK.GasketCellEnergy
