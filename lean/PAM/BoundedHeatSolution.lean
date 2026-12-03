module

public import PAM.BoundedHeatExponential
public import PAM.BoundedSolution
public import PAM.BoundedHeatSemigroup
public import PAM.BoundedHeatCompatibility

/-!
# The original bounded kernel evolution and its initial-value problem

`boundedHeatEvolution` views the existing nonnegative-time kernel action as a real
curve, using time zero for negative arguments solely to express closed-domain
calculus. Every regularity and equation statement for this curve is on `[0, ∞)`.
At zero `HasDerivWithinAt` is the right derivative. No negative-time kernel
interpretation is asserted. The all-real exponential supplies a smooth extension.
-/

@[expose] public section

open Set
open scoped NNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The original kernel curve, with negative arguments clamped to zero for domain calculus. -/
def boundedHeatEvolution (t : ℝ) : G.Bounded →L[ℂ] G.Bounded :=
  G.boundedHeatOperator (Real.toNNReal t)

/-- On nonnegative times this real curve is exactly the existing kernel action. -/
@[simp] theorem boundedHeatEvolution_coe (t : ℝ≥0) :
    G.boundedHeatEvolution (t : ℝ) = G.boundedHeatOperator t := by
  simp [boundedHeatEvolution]

/-- The kernel curve agrees with the original generator exponential on its full domain. -/
theorem boundedHeatEvolution_eq_exponential (t : ℝ) (ht : 0 ≤ t) :
    G.boundedHeatEvolution t = G.boundedExponential t := by
  rw [boundedHeatEvolution, G.boundedHeatOperator_eq_exponential, Real.coe_toNNReal _ ht]

/-- The physical kernel curve is continuously differentiable in operator norm on `[0, ∞)`. -/
theorem contDiffOn_one_boundedHeatEvolution :
    ContDiffOn ℝ 1 G.boundedHeatEvolution (Ici 0) :=
  G.contDiff_one_boundedExponential.contDiffOn.congr
    (fun t ht ↦ G.boundedHeatEvolution_eq_exponential t ht)

/-- The kernel curve satisfies the left-generator equation in operator norm.
The closed-domain derivative at zero is the right derivative. -/
theorem boundedHeatEvolution_hasDerivWithinAt (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt G.boundedHeatEvolution
      (G.boundedLaplacianOperator.comp (G.boundedHeatEvolution t)) (Ici 0) t := by
  rw [G.boundedHeatEvolution_eq_exponential t ht]
  exact (G.boundedExponential_hasDerivAt t).hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ G.boundedHeatEvolution_eq_exponential s hs) ht

/-- The same operator-norm derivative has the generator on the right. -/
theorem boundedHeatEvolution_hasDerivWithinAt_right (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt G.boundedHeatEvolution
      ((G.boundedHeatEvolution t).comp G.boundedLaplacianOperator) (Ici 0) t := by
  rw [G.boundedHeatEvolution_eq_exponential t ht]
  exact (G.boundedExponential_hasDerivAt_right t).hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ G.boundedHeatEvolution_eq_exponential s hs) ht

/-- At strictly positive times the kernel curve has the usual operator-norm derivative. -/
theorem boundedHeatEvolution_hasDerivAt (t : ℝ) (ht : 0 < t) :
    HasDerivAt G.boundedHeatEvolution
      (G.boundedLaplacianOperator.comp (G.boundedHeatEvolution t)) t :=
  (G.boundedHeatEvolution_hasDerivWithinAt t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- The right operator-norm derivative of the original kernel action at zero is `P-I`. -/
theorem boundedHeatEvolution_hasDerivWithinAt_zero :
    HasDerivWithinAt G.boundedHeatEvolution G.boundedLaplacianOperator (Ici 0) 0 := by
  simpa [boundedHeatEvolution] using G.boundedHeatEvolution_hasDerivWithinAt 0 le_rfl

/-- Every bounded physical initial function yields a supremum-norm `C¹` kernel solution.
Both regularity and derivatives use `[0, ∞)`; the derivative at zero is from the right. -/
theorem boundedHeatEvolution_solves (f : G.Bounded) :
    ContDiffOn ℝ 1 (fun t ↦ G.boundedHeatEvolution t f) (Ici 0) ∧
      G.boundedHeatEvolution 0 f = f ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ G.boundedHeatEvolution s f)
        (G.boundedLaplacianOperator (G.boundedHeatEvolution t f)) (Ici 0) t := by
  refine ⟨(G.contDiff_one_boundedExponential_apply f).contDiffOn.congr
    (fun t ht ↦ congrArg (fun T ↦ T f) (G.boundedHeatEvolution_eq_exponential t ht)),
    by simp [boundedHeatEvolution], ?_⟩
  intro t ht
  rw [G.boundedHeatEvolution_eq_exponential t ht]
  exact (G.boundedExponential_apply_hasDerivAt f t).hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ congrArg (fun T ↦ T f) (G.boundedHeatEvolution_eq_exponential s hs)) ht

/-- Uniqueness of the original kernel solution among continuous supremum-norm curves
with the evolution derivatives within `[0, ∞)`, including the right derivative at zero. -/
theorem boundedHeatSolution_unique (f : G.Bounded) (v : ℝ → G.Bounded)
    (hv : ContinuousOn v (Ici 0))
    (hv' : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (G.boundedLaplacianOperator (v t)) (Ici 0) t)
    (h0 : v 0 = f) : EqOn v (fun t ↦ G.boundedHeatEvolution t f) (Ici 0) := by
  intro t ht
  change v t = G.boundedHeatEvolution t f
  rw [G.boundedHeatEvolution_eq_exponential t ht]
  exact G.boundedSolution_unique f v hv hv' h0 ht

/-- In particular, the supremum-norm `C¹` initial-value problem has a unique kernel solution. -/
theorem boundedHeatSolution_unique_c1 (f : G.Bounded) (v : ℝ → G.Bounded)
    (hv : ContDiffOn ℝ 1 v (Ici 0))
    (hv' : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (G.boundedLaplacianOperator (v t)) (Ici 0) t)
    (h0 : v 0 = f) : EqOn v (fun t ↦ G.boundedHeatEvolution t f) (Ici 0) :=
  G.boundedHeatSolution_unique f v hv.continuousOn hv' h0

/-- At every physical vertex, the existing kernel action satisfies the original graph equation. -/
theorem boundedHeatEvolution_apply_hasDerivWithinAt (f : G.Bounded) (x : V)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ G.boundedHeatEvolution s f x)
      (G.laplacian (G.boundedHeatEvolution t f) x) (Ici 0) t := by
  rw [G.boundedHeatEvolution_eq_exponential t ht]
  exact (G.boundedExponential_apply_apply_hasDerivAt f x t).hasDerivWithinAt.congr_of_mem
    (fun s hs ↦ congrArg (fun T ↦ T f x) (G.boundedHeatEvolution_eq_exponential s hs)) ht

end

end PAM.LocallyFiniteGraph.WeightedGraph
