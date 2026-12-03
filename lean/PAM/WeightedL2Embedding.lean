module

public import PAM.WeightedL2

/-!
# Finitely supported functions in the weighted Hilbert space

The embedding scales the original vertex values by the square root of the original mass.
Its range is dense without any uniform lower or upper bound on the masses.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Topology

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Finitely supported physical functions embedded in the scaled Hilbert coordinates. -/
def finiteEmbedding : (V →₀ ℂ) →ₗ[ℂ] G.Hilbert where
  toFun f := ⟨fun x ↦ (G.rootMass x : ℂ) * f x, by
    apply Memℓp.of_exponent_ge (memℓp_zero ?_) zero_le
    exact f.support.finite_toSet.subset (by
      intro x hx
      apply Finsupp.mem_support_iff.mpr
      exact fun hf ↦ hx (by simp [hf]))⟩
  map_add' f g := by
    apply lp.ext
    funext x
    exact mul_add _ _ _
  map_smul' a f := by
    apply lp.ext
    funext x
    change (G.rootMass x : ℂ) * (a * f x) = a * ((G.rootMass x : ℂ) * f x)
    ring

/-- The encoded coordinate retains exactly the original mass scaling. -/
@[simp] theorem finiteEmbedding_apply (f : V →₀ ℂ) (x : V) :
    G.finiteEmbedding f x = (G.rootMass x : ℂ) * f x := rfl

/-- Decoding the finite-support embedding recovers every original vertex value. -/
@[simp] theorem value_finiteEmbedding (f : V →₀ ℂ) (x : V) :
    G.value (G.finiteEmbedding f) x = f x := by
  simp [value, G.rootMass_ne_zero]

/-- The finite-support embedding loses no functions. -/
theorem finiteEmbedding_injective : Function.Injective G.finiteEmbedding := by
  intro f g h
  ext x
  simpa using congrArg (fun u ↦ G.value u x) h

/-- A single physical value is embedded as the corresponding scaled Hilbert coordinate. -/
@[simp] theorem finiteEmbedding_single [DecidableEq V] (x : V) (a : ℂ) :
    G.finiteEmbedding (Finsupp.single x a) = lp.single 2 x ((G.rootMass x : ℂ) * a) := by
  classical
  ext y
  by_cases h : y = x
  · subst y; simp
  · simp [lp.single_apply, h]

/-- Finite-support physical functions are dense in the full weighted Hilbert space. -/
theorem finiteEmbedding_denseRange : DenseRange G.finiteEmbedding := by
  classical
  intro u
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp) u)
  apply Filter.Eventually.of_forall
  intro s
  change (∑ x ∈ s, lp.single 2 x (u x)) ∈ G.finiteEmbedding.range
  apply Submodule.sum_mem
  intro x hx
  refine ⟨Finsupp.single x (u x / (G.rootMass x : ℂ)), ?_⟩
  rw [G.finiteEmbedding_single]
  congr 1
  exact mul_div_cancel₀ _ (by exact_mod_cast G.rootMass_ne_zero x)

/-- Pairing an arbitrary Hilbert vector with a finite-support test is the existing pairing. -/
theorem inner_finiteEmbedding (u : G.Hilbert) (f : V →₀ ℂ) :
    inner ℂ u (G.finiteEmbedding f) = G.weightedInner (G.value u) f := by
  classical
  rw [G.inner_eq_tsum_weighted]
  simp_rw [G.value_finiteEmbedding]
  rw [tsum_eq_sum (s := f.support) (fun x hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx]
    simp)]
  rfl

/-- The Hilbert inner product of embedded tests is their original weighted pairing. -/
theorem inner_finiteEmbedding_finiteEmbedding (f g : V →₀ ℂ) :
    inner ℂ (G.finiteEmbedding f) (G.finiteEmbedding g) = G.weightedInner f g := by
  rw [G.inner_finiteEmbedding]
  congr 1
  funext x
  exact G.value_finiteEmbedding f x

/-- The squared embedded norm is the finite sum with the full original vertex masses. -/
theorem norm_finiteEmbedding_sq (f : V →₀ ℂ) :
    ‖G.finiteEmbedding f‖ ^ 2 = f.sum (fun x fx ↦ G.mass x * ‖fx‖ ^ 2) := by
  classical
  rw [G.norm_sq_eq_tsum_weighted]
  simp_rw [G.value_finiteEmbedding]
  rw [tsum_eq_sum (s := f.support) (fun x hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx]
    simp)]
  rfl

/-- The weighted norm of a finite-support physical function, expressed as a finite sum. -/
def finiteWeightedNorm (f : V →₀ ℂ) : ℝ :=
  Real.sqrt (f.sum (fun x fx ↦ G.mass x * ‖fx‖ ^ 2))

/-- The Hilbert embedding is isometric for the original finite weighted norm. -/
theorem norm_finiteEmbedding (f : V →₀ ℂ) :
    ‖G.finiteEmbedding f‖ = G.finiteWeightedNorm f := by
  rw [finiteWeightedNorm, ← G.norm_finiteEmbedding_sq]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

end

end PAM.LocallyFiniteGraph.WeightedGraph
