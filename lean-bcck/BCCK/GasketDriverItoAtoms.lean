module

public import BCCK.GasketIsonormalDrivers
public import BCCK.IsonormalFiltration
public import BCCK.GasketSimulationCoefficients

/-! # The elementary stochastic integrals on the actual gasket Brownian coordinates -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section

namespace BCCK.GasketDriverItoAtoms

open GasketIsonormalDrivers

local notation "N" => noise.indexedNoise

/-- A literal adapted elementary scalar integrand along a gasket coordinate. -/
def atom (x : Vertex) (a b : ℝ≥0) (hab : a ≤ b) (ξ : Sample → ℝ)
    (hξ : Measurable[noise.filtration a] ξ) (hξ₂ : MemLp ξ 2 law) :
    PAM.IntrinsicSimpleIntegral.Atom N where
  left := a
  right := b
  ordered := hab
  site := direction x
  coefficient := ξ
  measurable := by
    rw [← IsonormalFiltration.filtration_eq noise temporalBasis]
    exact hξ
  memLp := hξ₂

/-- The original elementary integral is precisely the scalar Brownian increment sum
at a single interval, on the very probability space that supplies the driver. -/
theorem atom_integral_ae (x : Vertex) (a b : ℝ≥0) (hab : a ≤ b) (ξ : Sample → ℝ)
    (hξ : Measurable[noise.filtration a] ξ) (hξ₂ : MemLp ξ 2 law) :
    PAM.IntrinsicSimpleIntegral.atomIntegral N (atom x a b hab ξ hξ hξ₂) =ᵐ[law]
      (fun ω ↦ ξ ω * (driver x b ω - driver x a ω)) := by
  filter_upwards [increment_indexed_ae x a b] with ω hω
  exact congrArg (fun r : ℝ ↦ ξ ω * r) hω.symm

/-- The mesh diffusion coefficient is exactly the coordinate scalar used in its
elementary Brownian integral. -/
def diffusionCoefficient (β : ℝ) (u : Vertex → ℝ) (x : Vertex) : ℝ :=
  β / Real.sqrt (GasketSimulationCoefficients.mass x.val) * u x

theorem diffusion_eq (β : ℝ) (u : PAM.GasketFiniteCells.Point → ℝ) (x : Vertex) :
    diffusionCoefficient β (fun y ↦ u y.val) x =
      GasketSimulationCoefficients.diffusion β u x.val := rfl

end BCCK.GasketDriverItoAtoms
