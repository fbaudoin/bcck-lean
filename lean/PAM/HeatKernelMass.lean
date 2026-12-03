module

public import PAM.HeatKernel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conservation of the physical heat-kernel mass

Finite-support transition densities retain their original weighted mass. Their
Poisson exponential series has nonnegative terms, so genuine product summability
allows summing first in vertices and then in the number of transition steps.
The constant function need not belong to the weighted Hilbert space.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : NormedAlgebra ℚ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

private def finiteMass (f : V →₀ ℂ) : ℂ := f.sum (fun x a ↦ (G.mass x : ℂ) * a)

private theorem finiteMass_transition (f : V →₀ ℂ) :
    G.finiteMass (G.transitionFinsupp f) = G.finiteMass f := by
  classical
  unfold finiteMass
  rw [Finsupp.sum_of_support_subset _ (G.support_transitionFinsupp_subset_halo f)
    (fun x a ↦ (G.mass x : ℂ) * a) (by intro x _; simp)]
  simp_rw [G.transitionFinsupp_apply, G.transitionAction_eq_sum f _ f.support
    (Finset.Subset.refl _), Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul,
    G.mass_mul_transition]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  have hc : (∑ x ∈ G.halo f.support, G.conductance x y) = G.mass y := by
    simp_rw [G.symmetric _ y]
    change (∑ x ∈ G.halo f.support, G.conductance y x) =
      ∑ x ∈ G.neighbors y, G.conductance y x
    symm
    apply Finset.sum_subset (G.neighbors_subset_halo hy)
    intro x _ hx
    exact G.conductance_eq_zero_of_not_mem_neighbors hx
  rw [hc]

private def walkDensity (n : ℕ) (x : V) : V →₀ ℂ :=
  (G.transitionFinsupp ^ n) (Finsupp.single x (G.mass x : ℂ)⁻¹)

private theorem walkDensity_mass (n : ℕ) (x : V) : G.finiteMass (G.walkDensity n x) = 1 := by
  induction n with
  | zero =>
    have hx : (G.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.mass_pos x).ne'
    simp [walkDensity, finiteMass, hx]
  | succ n ih =>
    change G.finiteMass ((G.transitionFinsupp ^ (n + 1)) _) = _
    rw [pow_succ']
    exact (G.finiteMass_transition _).trans ih

private theorem value_transition_pow_kernelVector (n : ℕ) (x y : V) :
    G.value ((G.transitionOperator ^ n) (G.kernelVector x)) y = G.walkDensity n x y := by
  induction n generalizing y with
  | zero =>
    simp [walkDensity, G.value_kernelVector, Finsupp.single_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, G.value_transitionOperator]
    change G.transitionAction _ y = ((G.transitionFinsupp ^ (n + 1))
      (Finsupp.single x (G.mass x : ℂ)⁻¹)) y
    rw [pow_succ']
    change G.transitionAction _ y = (G.transitionFinsupp (G.walkDensity n x)) y
    rw [G.transitionFinsupp_apply]
    congr 1
    funext z
    exact ih z

private def walkProbability (n : ℕ) (x y : V) : ℝ :=
  (G.walkDensity n x y).re * G.mass y

private theorem walkProbability_nonneg (n : ℕ) (x y : V) :
    0 ≤ G.walkProbability n x y := by
  unfold walkProbability
  rw [← G.value_transition_pow_kernelVector]
  exact mul_nonneg
    ((G.physicallyNonnegative_transitionOperator_pow n
      (G.physicallyNonnegative_kernelVector x) y).2) (G.mass_pos y).le

private theorem summable_walkProbability (n : ℕ) (x : V) :
    Summable (G.walkProbability n x) := by
  apply summable_of_ne_finset_zero (s := (G.walkDensity n x).support)
  intro y hy
  simp [walkProbability, Finsupp.notMem_support_iff.mp hy]

private theorem tsum_walkProbability (n : ℕ) (x : V) :
    ∑' y, G.walkProbability n x y = 1 := by
  classical
  rw [tsum_eq_sum (s := (G.walkDensity n x).support) (fun y hy ↦ by
    simp [walkProbability, Finsupp.notMem_support_iff.mp hy])]
  have h := congrArg Complex.re (G.walkDensity_mass n x)
  simpa only [finiteMass, Finsupp.sum, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, walkProbability,
    Complex.one_re, mul_comm] using h

private theorem scaled_power_apply (t : ℝ) (n : ℕ) (u : G.Hilbert) :
    ((t • G.transitionOperator) ^ n) u = (t ^ n) • ((G.transitionOperator ^ n) u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, smul_apply, ih,
      G.transitionOperator.map_smul_of_tower, smul_smul]
    rw [pow_succ', pow_succ', mul_apply_eq_comp]

private def exponentialWeight (t : ℝ) (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹ * t ^ n

private theorem hasSum_exponentialWeight (t : ℝ) :
    HasSum (exponentialWeight t) (Real.exp t) := by
  change HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * t ^ n) (Real.exp t)
  simpa only [smul_eq_mul, Real.exp_eq_exp_ℝ] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t)

private theorem hasSum_exp_walkProbability (t : ℝ) (x y : V) :
    HasSum (fun n ↦ exponentialWeight t n * G.walkProbability n x y)
      ((G.value (NormedSpace.exp (t • G.transitionOperator) (G.kernelVector x)) y).re *
        G.mass y) := by
  have hs := ((G.pointEvaluation y).comp
    (ContinuousLinearMap.apply ℂ G.Hilbert (G.kernelVector x))).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G.transitionOperator))
  have hr := (Complex.hasSum_re hs).mul_right (G.mass y)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    G.pointEvaluation_apply] at hr
  convert hr using 1
  ext n
  simp only [smul_apply, G.scaled_power_apply]
  have he (c : ℝ) (u : G.Hilbert) : G.value (c • u) y = c • G.value u y := by
    simpa only [G.pointEvaluation_apply] using (G.pointEvaluation y).map_smul_of_tower c u
  simp only [he, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, G.value_transition_pow_kernelVector,
    exponentialWeight, walkProbability]
  ring

private theorem summable_weight_walkProbability (t : ℝ) (ht : 0 ≤ t) (x : V) :
    Summable (fun p : ℕ × V ↦ exponentialWeight t p.1 * G.walkProbability p.1 x p.2) := by
  apply (summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht _))
    (G.walkProbability_nonneg _ _ _))).2
  constructor
  · intro n
    exact (G.summable_walkProbability n x).mul_left ((n.factorial : ℝ)⁻¹ * t ^ n)
  · apply (hasSum_exponentialWeight t).summable.congr
    intro n
    simp only [tsum_mul_left, G.tsum_walkProbability, mul_one, exponentialWeight]

private theorem heatKernel_mul_mass_eq_series (t : ℝ) (x y : V) :
    G.heatKernel t x y * G.mass y = Real.exp (-t) *
      ∑' n, exponentialWeight t n * G.walkProbability n x y := by
  rw [G.heatKernel_symm t x y, heatKernel, heatKernelComplex,
    G.heatOperator_eq_exp_transition, smul_apply]
  have he (c : ℝ) (u : G.Hilbert) : G.value (c • u) y = c • G.value u y := by
    simpa only [G.pointEvaluation_apply] using (G.pointEvaluation y).map_smul_of_tower c u
  rw [he, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  exact congrArg (fun a ↦ Real.exp (-t) * a) (G.hasSum_exp_walkProbability t x y).tsum_eq.symm

/-- Every physical heat-kernel row is summable against the original vertex masses. -/
theorem summable_heatKernel_mass (t : ℝ) (ht : 0 ≤ t) (x : V) :
    Summable (fun y ↦ G.heatKernel t x y * G.mass y) := by
  simp_rw [G.heatKernel_mul_mass_eq_series]
  exact (G.summable_weight_walkProbability t ht x).prod_symm.prod.mul_left _

/-- The physical heat kernel conserves mass, without requiring the constant function in ℓ². -/
theorem tsum_heatKernel_mass (t : ℝ) (ht : 0 ≤ t) (x : V) :
    ∑' y, G.heatKernel t x y * G.mass y = 1 := by
  simp_rw [G.heatKernel_mul_mass_eq_series]
  rw [tsum_mul_left, (G.summable_weight_walkProbability t ht x).tsum_comm]
  simp_rw [tsum_mul_left, G.tsum_walkProbability, mul_one]
  rw [(hasSum_exponentialWeight t).tsum_eq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

end

end PAM.LocallyFiniteGraph.WeightedGraph
