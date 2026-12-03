module

public import BCCK.FiniteUniformizedDrift
public import BCCK.GasketSimulationCoefficients

/-! # The finite active gasket as an actual uniformized graph with boundary killing -/

@[expose] public section

open scoped BigOperators Classical
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace BCCK.GasketUniformizedDrift

open PAM.GasketFiniteCells GasketSimulationMesh GasketSimulationCoefficients
open FiniteUniformizedDrift

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

abbrev Vertex := ↥active

def weight (x y : Vertex) : ℝ := if y.val ∈ neighbors x.val then 1 else 0
def fullDegree (x : Vertex) : ℝ := (neighbors x.val).card
def meshMass (x : Vertex) : ℝ := mass x.val

theorem meshMass_pos (x : Vertex) : 0 < meshMass x := mass_pos x.property

theorem weight_nonneg (x y : Vertex) : 0 ≤ weight x y := by
  unfold weight
  split <;> norm_num

theorem weight_symm (x y : Vertex) : weight x y = weight y x := by
  have h : y.val ∈ neighbors x.val ↔ x.val ∈ neighbors y.val := by
    simp only [neighbors, Finset.mem_filter, active_subset x.property, active_subset y.property,
      true_and]
    exact ⟨edge_symmetric, edge_symmetric⟩
  simp only [weight, h]

def rate : ℝ := 1 + ∑ x : Vertex, activeDegree weight x / meshMass x

theorem degree_nonneg (x : Vertex) : 0 ≤ activeDegree weight x :=
  Finset.sum_nonneg (fun y _ ↦ weight_nonneg x y)

theorem rate_pos : 0 < rate :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun x _ ↦
    div_nonneg (degree_nonneg x) (meshMass_pos x).le))

theorem degree_le (x : Vertex) : activeDegree weight x ≤ rate * meshMass x := by
  rw [← div_le_iff₀ (meshMass_pos x)]
  have h := Finset.single_le_sum (f := fun y : Vertex ↦ activeDegree weight y / meshMass y)
    (fun y _ ↦ div_nonneg (degree_nonneg y) (meshMass_pos y).le) (Finset.mem_univ x)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

def graph : PAM.LocallyFiniteGraph.WeightedGraph Vertex :=
  FiniteUniformizedDrift.graph weight meshMass rate rate_pos meshMass_pos weight_symm
    weight_nonneg degree_le

theorem graph_mass (x : Vertex) : graph.mass x = rate * meshMass x :=
  mass_eq weight meshMass rate rate_pos meshMass_pos weight_symm weight_nonneg degree_le x

/-- The original physical clock for the normalized generator. -/
def physicalRate : ℝ := (5/3:ℝ)^4 * rate

theorem physicalRate_pos : 0 < physicalRate := mul_pos (by norm_num) rate_pos

def killedRow (u : Vertex → ℝ) (x : Vertex) : ℝ :=
  normalizedRow weight meshMass fullDegree rate rate_pos meshMass_pos weight_symm
    weight_nonneg degree_le u x

theorem activeSum (x : Vertex) (u : Point → ℝ) :
    (∑ y : Vertex, weight x y * u y.val) =
      ∑ y ∈ (neighbors x.val).filter (· ∈ active), u y := by
  have h : (neighbors x.val).filter (· ∈ active) =
      active.filter (· ∈ neighbors x.val) := by
    ext z
    simp [and_comm]
  rw [h, Finset.sum_filter]
  change (∑ y : Vertex, (if y.val ∈ neighbors x.val then (1 : ℝ) else 0) * u y.val) = _
  rw [Finset.sum_coe_sort active (fun y : Point ↦
    (if y ∈ neighbors x.val then (1 : ℝ) else 0) * u y)]
  apply Finset.sum_congr rfl
  intro y hy
  split <;> simp

/-- The normalized graph row with killing gives the literal source drift. -/
theorem drift_eq (u : Point → ℝ) (x : Vertex) :
    physicalRate * killedRow (fun y ↦ u y.val) x = drift u x.val := by
  unfold physicalRate killedRow
  rw [mul_assoc, row_eq, activeSum, drift, laplacian_diag]
  simp only [fullDegree, meshMass]
  ring

end BCCK.GasketUniformizedDrift
