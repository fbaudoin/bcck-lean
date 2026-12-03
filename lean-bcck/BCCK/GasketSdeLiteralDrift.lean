module

public import BCCK.GasketSdePredictableFixedPoint

/-! # The signed drift on its exact killed mesh and ordinary time intervals -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
set_option maxRecDepth 4096

namespace BCCK.GasketSdeLiteralDrift

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

open GasketIsonormalDrivers GasketSdePredictableFixedPoint

/-- The active field has the literal zero boundary values on the omitted mesh vertices. -/
def zeroExtension (u : Vertex → ℝ) (x : PAM.GasketFiniteCells.Point) : ℝ :=
  if hx : x ∈ GasketSimulationMesh.active then u ⟨x,hx⟩ else 0

theorem zeroExtension_active (u : Vertex → ℝ) (i : Vertex) :
    zeroExtension u i.val = u i := by
  simp [zeroExtension, i.property]

theorem drift_eq (u : Vertex → ℝ) (i : Vertex) :
    driftRow i u = GasketSimulationCoefficients.drift (zeroExtension u) i.val := by
  rw [← driftRow_eq]
  exact congrArg (driftRow i) (funext (zeroExtension_active u)).symm

/-- The diffusion rate is literally the mass-normalized signed source coefficient. -/
theorem diffusion_eq (β : ℝ) (u : Vertex → ℝ) (i : Vertex) :
    sigma β i * u i = GasketSimulationCoefficients.diffusion β (zeroExtension u) i.val := by
  rw [GasketSimulationCoefficients.diffusion, zeroExtension_active]
  rfl

theorem integrable_drift (U : Vertex → ℝ≥0 → ℝ) (hU : ∀ j, Continuous (U j))
    (i : Vertex) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ driftRow i (fun j ↦ U j s.toNNReal)) (Ioc 0 (t:ℝ)) := by
  have hc : Continuous (fun s : ℝ ↦ driftRow i (fun j ↦ U j s.toNNReal)) := by
    simp only [coefficient_apply]
    exact continuous_finsetSum _ (fun j _ ↦
      continuous_const.mul ((hU j).comp continuous_real_toNNReal))
  exact hc.integrableOn_Ioc

end BCCK.GasketSdeLiteralDrift
