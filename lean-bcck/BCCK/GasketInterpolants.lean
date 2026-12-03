module
public import BCCK.GasketCellGluing
public import Mathlib.Topology.ContinuousMap.Compact

/-! Genuine continuous finite-cell interpolants of arbitrary raw plane data. Each child
is glued through the actual compact-cell quotient; no continuous address selector is used. -/
@[expose] public section
open Set Function
open scoped BigOperators
noncomputable section
namespace BCCK.GasketInterpolants
open GasketCompactSet GasketAddresses GasketBarycentric GasketCellGluing

structure Interpolant (f : Plane → ℝ) where
  value : C(Compact,ℝ)
  boundary : ∀ j : Fin 3, value (corner j) = f (vertex j)

def initial (f : Plane → ℝ) : Interpolant f where
  value := ⟨fun x ↦ ∑ i : Fin 3, weight i x.val * f (vertex i), by
    simp only [Fin.sum_univ_three]
    have h (i : Fin 3) : Continuous (fun x : Compact ↦ weight i x.val * f (vertex i)) :=
      ((continuous_weight i).comp continuous_subtype_val).mul continuous_const
    exact ((h 0).add (h 1)).add (h 2)⟩
  boundary j := by simp [corner,weight_vertex]

theorem childCompatible (f : Plane → ℝ) (v : ∀ i : Fin 3, Interpolant (f ∘ map i))
    (i j : Fin 3) : (v i).value (corner j) = (v j).value (corner i) := by
  rw [(v i).boundary j,(v j).boundary i]
  exact congrArg f (GasketCellEnergy.map_vertex_comm i j)

def refine (f : Plane → ℝ) (v : ∀ i : Fin 3, Interpolant (f ∘ map i)) : Interpolant f where
  value := glue (fun i ↦ (v i).value) (childCompatible f v)
  boundary j := by
    have hj : corner j = cell j (corner j) := by
      apply Subtype.ext
      exact (GasketCellEnergy.map_vertex_self j).symm
    rw [hj,glue_cell,(v j).boundary j]
    exact congrArg f (GasketCellEnergy.map_vertex_self j)

def interpolant : (n : ℕ) → (f : Plane → ℝ) → Interpolant f
  | 0, f => initial f
  | n+1, f => refine f (fun i ↦ interpolant n (f ∘ map i))

theorem interpolant_corner (n : ℕ) (f : Plane → ℝ) (j : Fin 3) :
    (interpolant n f).value (corner j) = f (vertex j) := (interpolant n f).boundary j

/-- Exact child formula for the actual continuous interpolant. -/
theorem interpolant_cell (n : ℕ) (f : Plane → ℝ) (i : Fin 3) (x : Compact) :
    (interpolant (n+1) f).value (cell i x) = (interpolant n (f ∘ map i)).value x :=
  glue_cell (fun j ↦ (interpolant n (f ∘ map j)).value)
    (childCompatible f (fun j ↦ interpolant n (f ∘ map j))) i x

/-- The interpolant really reads the selected actual child, despite discontinuous labels. -/
theorem interpolant_decompose (n : ℕ) (f : Plane → ℝ) (x : Compact) :
    (interpolant (n+1) f).value x =
      (interpolant n (f ∘ map (label x))).value (tail x) := by
  have he : x = cell (label x) (tail x) := Subtype.ext (label_tail x).symm
  conv_lhs => rw [he]
  exact interpolant_cell n f (label x) (tail x)

end BCCK.GasketInterpolants
