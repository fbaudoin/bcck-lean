module

public import PAM.HeatKernel

/-!
# The deterministic diagonal no-jump bound

The zeroth term of the positive transition exponential is retained in its actual
convergent series. This gives the first inequality of manuscript `eq:no-jump`
with the original physical kernel and vertex mass. No stochastic process or
path-event probability is constructed.
-/

@[expose] public section

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance lowerBoundRealNormedAlgebra : NormedAlgebra ℝ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance lowerBoundRatNormedAlgebra : NormedAlgebra ℚ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

private theorem value_le_exp_transition (t : ℝ) (ht : 0 ≤ t)
    (u : G.Hilbert) (hu : G.PhysicallyNonnegative u) (x : V) :
    (G.value u x).re ≤
      (G.value (NormedSpace.exp (t • G.transitionOperator) u) x).re := by
  have hp : ∀ n : ℕ, G.PhysicallyNonnegative (((t • G.transitionOperator) ^ n) u) := by
    intro n
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, smul_apply]
      exact G.physicallyNonnegative_smul t ht
        (G.physicallyNonnegative_transitionOperator ih)
  have hs := Complex.hasSum_re (((G.pointEvaluation x).comp
    (ContinuousLinearMap.apply ℂ G.Hilbert u)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G.transitionOperator)))
  have hn : ∀ n : ℕ, 0 ≤ ((G.pointEvaluation x).comp
      (ContinuousLinearMap.apply ℂ G.Hilbert u)
        ((n.factorial : ℝ)⁻¹ • (t • G.transitionOperator) ^ n)).re := by
    intro n
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_apply,
      G.pointEvaluation_apply]
    exact (G.physicallyNonnegative_smul _ (inv_nonneg.mpr (Nat.cast_nonneg _)) (hp n) x).2
  have h := hs.summable.le_tsum 0 (fun n _ ↦ hn n)
  rw [hs.tsum_eq] at h
  simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, G.pointEvaluation_apply] using h

/-- The deterministic diagonal part of manuscript `eq:no-jump`, with original masses. -/
theorem exp_neg_le_heatKernel_diagonal_mul_mass (t : ℝ) (ht : 0 ≤ t) (x : V) :
    Real.exp (-t) ≤ G.heatKernel t x x * G.mass x := by
  have h := G.value_le_exp_transition t ht (G.kernelVector x)
    (G.physicallyNonnegative_kernelVector x) x
  rw [G.value_kernelVector] at h
  simp only [ite_true, ← Complex.ofReal_inv, Complex.ofReal_re] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-t)).le
  have he : G.heatKernel t x x = Real.exp (-t) *
      (G.value (NormedSpace.exp (t • G.transitionOperator) (G.kernelVector x)) x).re := by
    unfold heatKernel heatKernelComplex
    rw [G.heatOperator_eq_exp_transition, smul_apply]
    have hv (c : ℝ) (u : G.Hilbert) : G.value (c • u) x = c • G.value u x := by
      simpa only [G.pointEvaluation_apply] using (G.pointEvaluation x).map_smul_of_tower c u
    rw [hv]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [← he] at hm
  have hmass := mul_le_mul_of_nonneg_right hm (G.mass_pos x).le
  change Real.exp (-t) * (G.mass x)⁻¹ * G.mass x ≤
    G.heatKernel t x x * G.mass x at hmass
  rw [mul_assoc, inv_mul_cancel₀ (show G.mass x ≠ 0 from (G.mass_pos x).ne'),
    mul_one] at hmass
  exact hmass

end

end PAM.LocallyFiniteGraph.WeightedGraph
