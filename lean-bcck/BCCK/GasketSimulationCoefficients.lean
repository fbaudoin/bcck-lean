module
public import BCCK.GasketSimulationMesh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The literal finite Itô coefficients of the source simulation -/

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4096

namespace BCCK.GasketSimulationCoefficients

open PAM.GasketFiniteCells GasketSimulationMesh

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

def cornersAt (z : Point) : Finset Point := corners.image (fun b ↦ z + b)

def incident (n : ℕ) (x : Point) : Finset Point :=
  (cells n).filter (fun a ↦ x ∈ cornersAt a)

/-- Each mesh cell contributes a third of its normalized mass at each corner. -/
def vertexMass (n : ℕ) (x : Point) : ℝ := ((incident n x).card : ℝ) / 3^5

theorem vertexMass_pos {n : ℕ} {x : Point} (hx : x ∈ vertices n) : 0 < vertexMass n x := by
  obtain ⟨a,ha,z,hz,rfl⟩ := (mem_vertices n x).mp hx
  have hn : 0 < (incident n (a+z)).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,Finset.mem_image_of_mem _ hz⟩⟩
  exact div_pos (by exact_mod_cast hn) (by norm_num)

@[irreducible] def mass (x : Point) : ℝ := vertexMass 9 x

private theorem active_mass_pos (n : ℕ) {x : Point} (hx : x ∈ activeAt n) :
    0 < vertexMass n x := vertexMass_pos (Finset.mem_sdiff.mp hx).1

theorem mass_pos {x : Point} (hx : x ∈ active) : 0 < mass x := by
  unfold active at hx
  unfold mass
  exact active_mass_pos 9 hx

/-- Neighbors are counted in the whole truncation, including Dirichlet corners. -/
def neighbors (x : Point) : Finset Point :=
  truncationVertices.filter (Edge 9 x)

def boundaryExtension (u : Point → ℝ) (x : Point) : ℝ :=
  if x ∈ active then u x else 0

theorem zero_on_boundary (u : Point → ℝ) {x : Point} (hx : x ∈ boundary) :
    boundaryExtension u x = 0 := by
  have hn : x ∉ active := not_active_of_boundary hx
  exact ite_eq_right hn

theorem reflecting_origin (u : Point → ℝ) :
    boundaryExtension u 0 = u 0 :=
  ite_eq_left origin_active

/-- The active combinatorial Laplacian with the two remote coordinates set to zero. -/
def laplacian (u : Point → ℝ) (x : Point) : ℝ :=
  ∑ y ∈ neighbors x, (u x-boundaryExtension u y)

theorem laplacian_diag (u : Point → ℝ) (x : Point) :
    laplacian u x = (neighbors x).card * u x -
      ∑ y ∈ (neighbors x).filter (· ∈ active), u y := by
  rw [laplacian,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_filter]
  rfl

/-- The deterministic drift in the source's unnormalized lattice coordinates. -/
def drift (u : Point → ℝ) (x : Point) : ℝ := -(5/3:ℝ)^4 * laplacian u x / mass x

/-- The coefficient of the independent Brownian motion at a vertex. -/
def diffusion (β : ℝ) (u : Point → ℝ) (x : Point) : ℝ := β / Real.sqrt (mass x) * u x

def initial (_ : Point) : ℝ := 1

/-- Spatial white noise tested against a mesh function has the exact mass pairing. -/
theorem covariance_pairing (f g : Point → ℝ) :
    (∑ x ∈ active, (mass x * f x / Real.sqrt (mass x)) *
      (mass x * g x / Real.sqrt (mass x))) = ∑ x ∈ active, mass x * (f x*g x) := by
  apply Finset.sum_congr rfl
  intro x hx
  have hm := mass_pos hx
  have hs := Real.sqrt_ne_zero'.mpr hm
  have hsq : (Real.sqrt (mass x))^2 = mass x := Real.sq_sqrt hm.le
  calc
    _ = (mass x)^2 * (f x*g x) / (Real.sqrt (mass x))^2 := by
      field_simp
    _ = _ := by rw [hsq]; field_simp [hm.ne']

/-- The displayed quadrature counts cells of the display region only. -/
def displayAverage (u : Point → ℝ) : ℝ :=
  (∑ x ∈ displayVertices, vertexMass 8 x * u x) / 3^4

end BCCK.GasketSimulationCoefficients
