module
public import BCCK.GasketCompactHarmonicOrthogonal

/-! # The exact one-cell contraction of harmonic corner oscillations -/

@[expose] public section
open Function Set
open scoped ENNReal
noncomputable section

namespace BCCK.GasketHarmonicChild
open GasketCompactSet GasketEnergyLimit GasketCellEnergy
open GasketCompactHarmonicOrthogonal

local notation "E" => limitEnergy
local notation "e" => GasketEnergyLimit.energy

theorem energy_children (n : ℕ) (f : Plane → ℝ) :
    e (n+1) f = (5/3:ℝ) * ∑ i : Fin 3, e n (f ∘ map i) := by
  simp only [energy, rawEnergy, ← Finset.mul_sum,pow_succ']
  ring

theorem child_minimal (f : Plane → ℝ) (hf : E f = ENNReal.ofReal (boundaryEnergy f))
    (i : Fin 3) : E (f ∘ map i) = ENNReal.ofReal (boundaryEnergy (f ∘ map i)) := by
  have hsum (n : ℕ) : (∑ j : Fin 3, e n (f ∘ map j)) = ∑ j : Fin 3, e 0 (f ∘ map j) := by
    apply mul_left_cancel₀ (show (5/3:ℝ) ≠ 0 by norm_num)
    rw [← energy_children n,← energy_children 0,mesh_eq_initial _ _ hf,mesh_eq_initial _ _ hf]
  have he (n : ℕ) : e n (f ∘ map i) = boundaryEnergy (f ∘ map i) := by
    have h0 (j : Fin 3) : e 0 (f ∘ map j) = boundaryEnergy (f ∘ map j) := by
      simp [energy,rawEnergy]
    apply le_antisymm _ (initial_le n _)
    by_contra! h
    have hh : (∑ j : Fin 3, e 0 (f ∘ map j)) < ∑ j : Fin 3, e n (f ∘ map j) :=
      Finset.sum_lt_sum (fun j _ ↦ (energy_monotone _) (Nat.zero_le n)) ⟨i,Finset.mem_univ _,by rwa [h0]⟩
    exact (not_lt_of_ge (hsum n).le) hh
  unfold limitEnergy
  simp_rw [he]
  exact ciSup_const

theorem six_values (f : Plane → ℝ) (hf : E f = ENNReal.ofReal (boundaryEnergy f)) :
    (fun i ↦ f (point i)) = harmonic (f (vertex 0)) (f (vertex 1)) (f (vertex 2)) := by
  apply values_eq_harmonic
  · exact ⟨rfl,rfl,rfl⟩
  · change GasketCellEnergy.valuesEnergy (fun i ↦ f (point i)) = (3/5:ℝ)*boundaryEnergy f
    have h1 := mesh_eq_initial 1 f hf
    change (5/3:ℝ)^1 * firstEnergy f = boundaryEnergy f at h1
    rw [pow_one] at h1
    rw [show GasketCellEnergy.valuesEnergy (fun i ↦ f (point i)) = firstEnergy f from
      (firstEnergy_six f).symm]
    linarith

theorem child_corners (f : Plane → ℝ) (hf : E f = ENNReal.ofReal (boundaryEnergy f))
    {l r : ℝ} (hb : ∀ j : Fin 3, f (vertex j) ∈ Icc l r) (i j : Fin 3) :
    f (map i (vertex j)) ∈
      Icc ((2/5:ℝ)*f (vertex i)+(3/5:ℝ)*l) ((2/5:ℝ)*f (vertex i)+(3/5:ℝ)*r) := by
  have h := six_values f hf
  have h3 := congrFun h (3 : Fin 6)
  have h4 := congrFun h (4 : Fin 6)
  have h5 := congrFun h (5 : Fin 6)
  change f (map 0 (vertex 1)) = _ at h3
  change f (map 0 (vertex 2)) = _ at h4
  change f (map 1 (vertex 2)) = _ at h5
  simp only [harmonic,Matrix.cons_val,
    PAM.GasketHarmonicExtension.midpoint₁, PAM.GasketHarmonicExtension.midpoint₂,
    PAM.GasketHarmonicExtension.midpoint₃] at h3 h4 h5
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  fin_cases i <;> fin_cases j
  · change (2/5:ℝ)*f (vertex 0)+(3/5:ℝ)*l ≤ f (map 0 (vertex 0)) ∧
      f (map 0 (vertex 0)) ≤ (2/5:ℝ)*f (vertex 0)+(3/5:ℝ)*r
    rw [map_vertex_self 0]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 0)+(3/5:ℝ)*l ≤ f (map 0 (vertex 1)) ∧
      f (map 0 (vertex 1)) ≤ (2/5:ℝ)*f (vertex 0)+(3/5:ℝ)*r
    rw [h3]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 0)+(3/5:ℝ)*l ≤ f (map 0 (vertex 2)) ∧
      f (map 0 (vertex 2)) ≤ (2/5:ℝ)*f (vertex 0)+(3/5:ℝ)*r
    rw [h4]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 1)+(3/5:ℝ)*l ≤ f (map 1 (vertex 0)) ∧
      f (map 1 (vertex 0)) ≤ (2/5:ℝ)*f (vertex 1)+(3/5:ℝ)*r
    rw [map_vertex_comm 1 0,h3]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 1)+(3/5:ℝ)*l ≤ f (map 1 (vertex 1)) ∧
      f (map 1 (vertex 1)) ≤ (2/5:ℝ)*f (vertex 1)+(3/5:ℝ)*r
    rw [map_vertex_self 1]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 1)+(3/5:ℝ)*l ≤ f (map 1 (vertex 2)) ∧
      f (map 1 (vertex 2)) ≤ (2/5:ℝ)*f (vertex 1)+(3/5:ℝ)*r
    rw [h5]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 2)+(3/5:ℝ)*l ≤ f (map 2 (vertex 0)) ∧
      f (map 2 (vertex 0)) ≤ (2/5:ℝ)*f (vertex 2)+(3/5:ℝ)*r
    rw [map_vertex_comm 2 0,h4]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 2)+(3/5:ℝ)*l ≤ f (map 2 (vertex 1)) ∧
      f (map 2 (vertex 1)) ≤ (2/5:ℝ)*f (vertex 2)+(3/5:ℝ)*r
    rw [map_vertex_comm 2 1,h5]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]
  · change (2/5:ℝ)*f (vertex 2)+(3/5:ℝ)*l ≤ f (map 2 (vertex 2)) ∧
      f (map 2 (vertex 2)) ≤ (2/5:ℝ)*f (vertex 2)+(3/5:ℝ)*r
    rw [map_vertex_self 2]
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2]

end BCCK.GasketHarmonicChild
