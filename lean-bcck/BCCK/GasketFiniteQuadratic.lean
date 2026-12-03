module
public import BCCK.GasketEnergyLimit
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Quadratic forms for the literal compact gasket mesh energies -/

@[expose] public section
open scoped BigOperators
noncomputable section

namespace BCCK.GasketFiniteQuadratic
open GasketCompactSet QuadraticMap

local notation "Q" => QuadraticMap ℝ (Plane → ℝ) ℝ

def edge (i j : Fin 3) : (Plane → ℝ) →ₗ[ℝ] ℝ :=
  (@LinearMap.proj ℝ Plane _ (fun _ => ℝ) _ _ (vertex i)) - LinearMap.proj (vertex j)

def edgeSquare (i j : Fin 3) : Q :=
  QuadraticMap.linMulLin (edge i j) (edge i j)

def restrict (i : Fin 3) : (Plane → ℝ) →ₗ[ℝ] (Plane → ℝ) where
  toFun f := f ∘ map i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exact quadratic form obtained by summing the literal edge squares. -/
def raw : ℕ → Q
  | 0 => edgeSquare 0 1 + edgeSquare 1 2 + edgeSquare 2 0
  | n+1 => ∑ i : Fin 3, (raw n).comp (restrict i)

theorem raw_eq (n : ℕ) (f : Plane → ℝ) : raw n f = GasketEnergyLimit.rawEnergy n f := by
  induction n generalizing f with
  | zero =>
    simp only [raw, add_apply, edgeSquare, QuadraticMap.linMulLin_apply,
      edge, LinearMap.sub_apply, LinearMap.proj_apply, GasketEnergyLimit.rawEnergy,
      GasketCellEnergy.boundaryEnergy, PAM.GasketHarmonicExtension.boundaryEnergy]
    ring
  | succ n ih =>
    simp only [raw, sum_apply, QuadraticMap.comp_apply, restrict,
      LinearMap.coe_mk, AddHom.coe_mk, GasketEnergyLimit.rawEnergy, ih]

/-- The scaling of the physical energy is part of the finite quadratic form. -/
def mesh (n : ℕ) : Q := (5/3 : ℝ)^n • raw n

theorem mesh_eq (n : ℕ) (f : Plane → ℝ) : mesh n f = GasketEnergyLimit.energy n f := by
  rw [mesh,smul_apply,smul_eq_mul,raw_eq]
  rfl

end BCCK.GasketFiniteQuadratic
