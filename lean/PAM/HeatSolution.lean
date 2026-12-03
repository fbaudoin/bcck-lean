module

public import PAM.HeatOperator
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The heat initial-value problem on nonnegative time

Solutions take values in the existing mass-scaled Hilbert model. The equation uses its
unchanged bounded generator. Derivatives on `[0, ∞)` are within that domain, hence at
zero they are right derivatives. Uniqueness holds already for continuous solutions
with these derivatives, and in particular for continuously differentiable solutions.
-/

@[expose] public section

open Set

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The heat curve solves the initial-value problem in the `C¹` class on `[0, ∞)`.
The derivative is within `[0, ∞)`; at zero this is the right derivative. -/
theorem heatOperator_solves (u : G.Hilbert) :
    ContDiffOn ℝ 1 (fun t ↦ G.heatOperator t u) (Ici 0) ∧
      G.heatOperator 0 u = u ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ G.heatOperator s u)
        (G.laplacianOperator (G.heatOperator t u)) (Ici 0) t := by
  exact ⟨(G.contDiff_one_heatOperator_apply u).contDiffOn,
    G.heatOperator_zero_apply u, fun t _ ↦
      (G.heatOperator_apply_hasDerivAt u t).hasDerivWithinAt⟩

/-- Uniqueness on `[0, ∞)` with within-domain derivatives, including the right derivative
at zero. Only continuity and the evolution derivatives are needed. -/
theorem heatSolution_unique (u : G.Hilbert) (v : ℝ → G.Hilbert)
    (hv : ContinuousOn v (Ici 0))
    (hv' : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (G.laplacianOperator (v t)) (Ici 0) t)
    (h0 : v 0 = u) : EqOn v (fun t ↦ G.heatOperator t u) (Ici 0) := by
  intro t ht
  have hvcc : ContinuousOn v (Icc 0 t) := hv.mono (fun _ hx ↦ hx.1)
  have hdist := dist_le_of_trajectories_ODE
    (v := fun (_ : ℝ) (w : G.Hilbert) ↦ G.laplacianOperator w)
    (K := ‖G.laplacianOperator‖₊) (δ := 0)
    (fun _ ↦ G.laplacianOperator.lipschitzWith) hvcc
    (fun s hs ↦ (hv' s hs.1).mono (fun _ hx ↦ le_trans hs.1 hx))
    (G.continuous_heatOperator_apply u).continuousOn
    (fun s _ ↦ (G.heatOperator_apply_hasDerivAt u s).hasDerivWithinAt)
    (by simp [h0]) t ⟨ht, le_rfl⟩
  simpa only [zero_mul, dist_le_zero] using hdist

/-- In particular, the continuously differentiable initial-value problem has a unique
solution. `ContDiffOn` and the equation both use the closed domain `[0, ∞)`. -/
theorem heatSolution_unique_c1 (u : G.Hilbert) (v : ℝ → G.Hilbert)
    (hv : ContDiffOn ℝ 1 v (Ici 0))
    (hv' : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (G.laplacianOperator (v t)) (Ici 0) t)
    (h0 : v 0 = u) : EqOn v (fun t ↦ G.heatOperator t u) (Ici 0) :=
  G.heatSolution_unique u v hv.continuousOn hv' h0

/-- The physical vertex values satisfy the original graph heat equation. The projection
uses `value`, rather than the stored square-root-mass-scaled coordinate. -/
theorem value_heatOperator_hasDerivAt (u : G.Hilbert) (x : V) (t : ℝ) :
    HasDerivAt (fun s ↦ G.value (G.heatOperator s u) x)
      (G.laplacian (G.value (G.heatOperator t u)) x) t := by
  have h := ((G.pointEvaluation x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (G.heatOperator_apply_hasDerivAt u t)
  simpa [Function.comp_def, G.value_laplacianOperator] using h

end

end PAM.LocallyFiniteGraph.WeightedGraph
