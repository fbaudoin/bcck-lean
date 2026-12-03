module
public import BCCK.GasketSimulationCoefficients
public import BCCK.GasketDyadicCellPartition

/-! # The normalized displayed quadrature uses only cells of the displayed region -/

@[expose] public section
open Finset MeasureTheory
open scoped Classical BigOperators ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

namespace BCCK.GasketSimulationCoefficients

open PAM.GasketFiniteCells GasketSimulationMesh
open GasketDilationSpace GasketNormalizedMeasure

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

private theorem cornersAt_subset {n : ℕ} {a : Point} (ha : a ∈ cells n) :
    cornersAt a ⊆ vertices n := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  exact (mem_vertices n (a+z)).mpr ⟨a,ha,z,hz,rfl⟩

/-- Incidence counting is exactly the sum of three equal corner weights per cell. -/
theorem sum_vertexMass (n : ℕ) (u : Point → ℝ) :
    (∑ x ∈ vertices n, vertexMass n x * u x) =
      (∑ a ∈ cells n, ∑ z ∈ cornersAt a, u z) / 3^5 := by
  unfold vertexMass
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have hcount (x : Point) :
      ((incident n x).card : ℝ) * u x = ∑ a ∈ cells n, if x ∈ cornersAt a then u x else 0 := by
    rw [← Finset.sum_filter]
    change ((incident n x).card : ℝ) * u x = ∑ a ∈ incident n x, u x
    rw [Finset.sum_const,nsmul_eq_mul]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext z
  simp only [Finset.mem_filter,and_iff_right_iff_imp]
  exact fun hz ↦ cornersAt_subset ha hz

theorem display_mass :
    (normalized).real (GasketUnitVolume.expanded 4) = 3^4 := by
  rw [Measure.real,GasketUnitVolume.expanded,image_mass,compact_mass,mul_one]
  rw [ENNReal.toReal_ofReal (by positivity)]
  norm_num

theorem displayAverage_eq_cell_corner_averages (u : Point → ℝ) :
    displayAverage u =
      (∑ a ∈ cells 8, ∑ z ∈ cornersAt a, u z) / (3*(3:ℝ)^8) := by
  unfold displayAverage displayVertices
  rw [sum_vertexMass,div_div]
  norm_num

private theorem cornersAt_card (a : Point) : (cornersAt a).card = 3 := by
  rw [cornersAt,Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
  decide

/-- The literal vertex quadrature preserves the constant one. -/
theorem displayAverage_one : displayAverage (fun _ ↦ 1) = 1 := by
  rw [displayAverage_eq_cell_corner_averages]
  simp only [Finset.sum_const,nsmul_eq_mul,cornersAt_card,mul_one,cells_card]
  norm_num

end BCCK.GasketSimulationCoefficients
