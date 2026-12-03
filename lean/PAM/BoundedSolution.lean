module

public import PAM.BoundedExponential
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The heat initial-value problem on nonnegative time

Solutions take values in the existing physical bounded-function model. The equation uses its
unchanged bounded generator. Derivatives on `[0, ∞)` are within that domain, hence at
zero they are right derivatives. Uniqueness holds already for continuous solutions
with these derivatives, and in particular for continuously differentiable solutions.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The heat curve solves the initial-value problem in the `C¹` class on `[0, ∞)`.
The derivative is within `[0, ∞)`; at zero this is the right derivative. -/
theorem boundedExponential_solves (u : G.Bounded) :
    ContDiffOn ℝ 1 (fun t ↦ G.boundedExponential t u) (Ici 0) ∧
      G.boundedExponential 0 u = u ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ G.boundedExponential s u)
        (G.boundedLaplacianOperator (G.boundedExponential t u)) (Ici 0) t := by
  exact ⟨(G.contDiff_one_boundedExponential_apply u).contDiffOn,
    G.boundedExponential_zero_apply u, fun t _ ↦
      (G.boundedExponential_apply_hasDerivAt u t).hasDerivWithinAt⟩

/-- Uniqueness on `[0, ∞)` with within-domain derivatives, including the right derivative
at zero. Only continuity and the evolution derivatives are needed. -/
theorem boundedSolution_unique (u : G.Bounded) (v : ℝ → G.Bounded)
    (hv : ContinuousOn v (Ici 0))
    (hv' : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (G.boundedLaplacianOperator (v t)) (Ici 0) t)
    (h0 : v 0 = u) : EqOn v (fun t ↦ G.boundedExponential t u) (Ici 0) := by
  intro t ht
  have hvcc : ContinuousOn v (Icc 0 t) := hv.mono (fun _ hx ↦ hx.1)
  have hdist := dist_le_of_trajectories_ODE
    (v := fun (_ : ℝ) (w : G.Bounded) ↦ G.boundedLaplacianOperator w)
    (K := ‖G.boundedLaplacianOperator‖₊) (δ := 0)
    (fun _ ↦ G.boundedLaplacianOperator.lipschitzWith) hvcc
    (fun s hs ↦ (hv' s hs.1).mono (fun _ hx ↦ le_trans hs.1 hx))
    (G.continuous_boundedExponential_apply u).continuousOn
    (fun s _ ↦ (G.boundedExponential_apply_hasDerivAt u s).hasDerivWithinAt)
    (by simp [h0]) t ⟨ht, le_rfl⟩
  simpa only [zero_mul, dist_le_zero] using hdist

/-- In particular, the continuously differentiable initial-value problem has a unique
solution. `ContDiffOn` and the equation both use the closed domain `[0, ∞)`. -/
theorem boundedSolution_unique_c1 (u : G.Bounded) (v : ℝ → G.Bounded)
    (hv : ContDiffOn ℝ 1 v (Ici 0))
    (hv' : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (G.boundedLaplacianOperator (v t)) (Ici 0) t)
    (h0 : v 0 = u) : EqOn v (fun t ↦ G.boundedExponential t u) (Ici 0) :=
  G.boundedSolution_unique u v hv.continuousOn hv' h0

/-- Every physical value of the bounded exponential solves the original graph heat equation. -/
theorem boundedExponential_apply_apply_hasDerivAt (f : G.Bounded) (x : V) (t : ℝ) :
    HasDerivAt (fun s ↦ G.boundedExponential s f x)
      (G.laplacian (G.boundedExponential t f) x) t := by
  have h := ((lp.evalCLM ℂ (fun _ : V ↦ ℂ) ∞ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    t (G.boundedExponential_apply_hasDerivAt f t)
  change HasDerivAt (fun s ↦ G.boundedExponential s f x)
    (G.boundedLaplacianOperator (G.boundedExponential t f) x) t at h
  simpa only [G.boundedLaplacianOperator_apply] using h

end

end PAM.LocallyFiniteGraph.WeightedGraph
