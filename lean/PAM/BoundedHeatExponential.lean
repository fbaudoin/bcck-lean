module

public import PAM.BoundedExponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Identification of bounded kernel evolution with the generator exponential

Finite transition densities give probability rows. The nonnegative Poisson product series
is summable, and dominates its complex product with any bounded physical function.
Finite weighted duality identifies every transition power before exchanging the two sums.
No supremum-norm density of finite-support functions is used.
-/

@[expose] public section

open scoped BigOperators Classical ENNReal NNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : NormedAlgebra ℚ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

private def boundedWalkMass (f : V →₀ ℂ) : ℂ := f.sum (fun x a ↦ (G.mass x : ℂ) * a)

private theorem boundedWalkMassTransition (f : V →₀ ℂ) :
    G.boundedWalkMass (G.transitionFinsupp f) = G.boundedWalkMass f := by
  classical
  unfold boundedWalkMass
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

private def boundedWalkDensity (n : ℕ) (x : V) : V →₀ ℂ :=
  (G.transitionFinsupp ^ n) (Finsupp.single x (G.mass x : ℂ)⁻¹)

private theorem boundedWalkDensityMass (n : ℕ) (x : V) :
    G.boundedWalkMass (G.boundedWalkDensity n x) = 1 := by
  induction n with
  | zero =>
    have hx : (G.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.mass_pos x).ne'
    simp [boundedWalkDensity, boundedWalkMass, hx]
  | succ n ih =>
    change G.boundedWalkMass ((G.transitionFinsupp ^ (n + 1)) _) = _
    rw [pow_succ']
    exact (G.boundedWalkMassTransition _).trans ih

private theorem boundedWalkValueTransitionPowKernelVector (n : ℕ) (x y : V) :
    G.value ((G.transitionOperator ^ n) (G.kernelVector x)) y = G.boundedWalkDensity n x y := by
  induction n generalizing y with
  | zero =>
    simp [boundedWalkDensity, G.value_kernelVector, Finsupp.single_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, G.value_transitionOperator]
    change G.transitionAction _ y = ((G.transitionFinsupp ^ (n + 1))
      (Finsupp.single x (G.mass x : ℂ)⁻¹)) y
    rw [pow_succ']
    change G.transitionAction _ y = (G.transitionFinsupp (G.boundedWalkDensity n x)) y
    rw [G.transitionFinsupp_apply]
    congr 1
    funext z
    exact ih z

private def boundedWalkProbability (n : ℕ) (x y : V) : ℝ :=
  (G.boundedWalkDensity n x y).re * G.mass y

private theorem boundedWalkProbabilityNonneg (n : ℕ) (x y : V) :
    0 ≤ G.boundedWalkProbability n x y := by
  unfold boundedWalkProbability
  rw [← G.boundedWalkValueTransitionPowKernelVector]
  exact mul_nonneg
    ((G.physicallyNonnegative_transitionOperator_pow n
      (G.physicallyNonnegative_kernelVector x) y).2) (G.mass_pos y).le

private theorem boundedWalkSummableProbability (n : ℕ) (x : V) :
    Summable (G.boundedWalkProbability n x) := by
  apply summable_of_ne_finset_zero (s := (G.boundedWalkDensity n x).support)
  intro y hy
  simp [boundedWalkProbability, Finsupp.notMem_support_iff.mp hy]

private theorem boundedWalkTsumProbability (n : ℕ) (x : V) :
    ∑' y, G.boundedWalkProbability n x y = 1 := by
  classical
  rw [tsum_eq_sum (s := (G.boundedWalkDensity n x).support) (fun y hy ↦ by
    simp [boundedWalkProbability, Finsupp.notMem_support_iff.mp hy])]
  have h := congrArg Complex.re (G.boundedWalkDensityMass n x)
  simpa only [boundedWalkMass, Finsupp.sum, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, boundedWalkProbability,
    Complex.one_re, mul_comm] using h

private theorem boundedWalkScaledPowerApply (t : ℝ) (n : ℕ) (u : G.Hilbert) :
    ((t • G.transitionOperator) ^ n) u = (t ^ n) • ((G.transitionOperator ^ n) u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, smul_apply, ih,
      G.transitionOperator.map_smul_of_tower, smul_smul]
    rw [pow_succ', pow_succ', mul_apply_eq_comp]

private def boundedWalkWeight (t : ℝ) (n : ℕ) : ℝ := (n.factorial : ℝ)⁻¹ * t ^ n

private theorem boundedWalkHasSumExponentialweight (t : ℝ) :
    HasSum (boundedWalkWeight t) (Real.exp t) := by
  change HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * t ^ n) (Real.exp t)
  simpa only [smul_eq_mul, Real.exp_eq_exp_ℝ] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t)

private theorem boundedWalkHasSumExpProbability (t : ℝ) (x y : V) :
    HasSum (fun n ↦ boundedWalkWeight t n * G.boundedWalkProbability n x y)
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
  simp only [smul_apply, G.boundedWalkScaledPowerApply]
  have he (c : ℝ) (u : G.Hilbert) : G.value (c • u) y = c • G.value u y := by
    simpa only [G.pointEvaluation_apply] using (G.pointEvaluation y).map_smul_of_tower c u
  simp only [he, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, G.boundedWalkValueTransitionPowKernelVector,
    boundedWalkWeight, boundedWalkProbability]
  ring

private theorem boundedWalkSummableWeightProbability (t : ℝ) (ht : 0 ≤ t) (x : V) :
    Summable (fun p : ℕ × V ↦
      boundedWalkWeight t p.1 * G.boundedWalkProbability p.1 x p.2) := by
  apply (summable_prod_of_nonneg (fun p ↦ mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht _))
    (G.boundedWalkProbabilityNonneg _ _ _))).2
  constructor
  · intro n
    exact (G.boundedWalkSummableProbability n x).mul_left ((n.factorial : ℝ)⁻¹ * t ^ n)
  · apply (boundedWalkHasSumExponentialweight t).summable.congr
    intro n
    simp only [tsum_mul_left, G.boundedWalkTsumProbability, mul_one, boundedWalkWeight]

private theorem boundedWalkHeatKernelMulMassEqSeries (t : ℝ) (x y : V) :
    G.heatKernel t x y * G.mass y = Real.exp (-t) *
      ∑' n, boundedWalkWeight t n * G.boundedWalkProbability n x y := by
  rw [G.heatKernel_symm t x y, heatKernel, heatKernelComplex,
    G.heatOperator_eq_exp_transition, smul_apply]
  have he (c : ℝ) (u : G.Hilbert) : G.value (c • u) y = c • G.value u y := by
    simpa only [G.pointEvaluation_apply] using (G.pointEvaluation y).map_smul_of_tower c u
  rw [he, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_assoc]
  exact congrArg (fun a ↦ Real.exp (-t) * a)
    (G.boundedWalkHasSumExpProbability t x y).tsum_eq.symm


private def boundedWalkPair (d : V →₀ ℂ) (f : V → ℂ) : ℂ :=
  d.sum (fun x a ↦ (G.mass x : ℂ) * a * f x)

private theorem boundedWalkPairTransition (d : V →₀ ℂ) (f : V → ℂ) :
    G.boundedWalkPair (G.transitionFinsupp d) f = G.boundedWalkPair d (G.transitionAction f) := by
  classical
  unfold boundedWalkPair
  rw [Finsupp.sum_of_support_subset _ (G.support_transitionFinsupp_subset_halo d)
    (fun x a ↦ (G.mass x : ℂ) * a * f x) (by intro x _; simp)]
  simp_rw [G.transitionFinsupp_apply, G.transitionAction_eq_sum d _ d.support
    (Finset.Subset.refl _), Finset.mul_sum, Finset.sum_mul, ← mul_assoc,
    ← Complex.ofReal_mul, G.mass_mul_transition]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  calc
    (∑ x ∈ G.halo d.support, (G.conductance x y : ℂ) * d y * f x) =
        d y * ∑ x ∈ G.halo d.support, (G.conductance y x : ℂ) * f x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [G.symmetric x y]
      ring
    _ = d y * ∑ x ∈ G.neighbors y, (G.conductance y x : ℂ) * f x := by
      congr 1
      symm
      apply Finset.sum_subset (G.neighbors_subset_halo hy)
      intro x _ hx
      simp [G.conductance_eq_zero_of_not_mem_neighbors hx]
    _ = (G.mass y : ℂ) * d y * G.transitionAction f y := by
      rw [← G.mass_mul_transitionAction]
      ring

private theorem boundedWalkPairDensity (n : ℕ) (x : V) (f : G.Bounded) :
    G.boundedWalkPair (G.boundedWalkDensity n x) f =
      (G.boundedTransitionOperator ^ n) f x := by
  induction n generalizing f with
  | zero =>
    have hx : (G.mass x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.mass_pos x).ne'
    simp [boundedWalkDensity, boundedWalkPair, hx]
  | succ n ih =>
    change G.boundedWalkPair ((G.transitionFinsupp ^ (n + 1)) _) f = _
    rw [pow_succ']
    change G.boundedWalkPair (G.transitionFinsupp (G.boundedWalkDensity n x)) f = _
    rw [G.boundedWalkPairTransition]
    change G.boundedWalkPair (G.boundedWalkDensity n x)
      (G.boundedTransitionOperator f) = _
    rw [ih, pow_succ, mul_apply_eq_comp]

private theorem boundedWalkOfRealProbability (n : ℕ) (x y : V) :
    (G.boundedWalkProbability n x y : ℂ) =
      (G.mass y : ℂ) * G.boundedWalkDensity n x y := by
  have h := (G.physicallyNonnegative_transitionOperator_pow n
    (G.physicallyNonnegative_kernelVector x) y).1
  rw [G.boundedWalkValueTransitionPowKernelVector] at h
  rw [boundedWalkProbability, Complex.ofReal_mul]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, h, mul_comm]

private theorem boundedWalkTsumProbabilityMul (n : ℕ) (x : V) (f : G.Bounded) :
    (∑' y, (G.boundedWalkProbability n x y : ℂ) * f y) =
      (G.boundedTransitionOperator ^ n) f x := by
  classical
  rw [tsum_eq_sum (s := (G.boundedWalkDensity n x).support) (fun y hy ↦ by
    simp [boundedWalkProbability, Finsupp.notMem_support_iff.mp hy])]
  simp_rw [G.boundedWalkOfRealProbability]
  exact G.boundedWalkPairDensity n x f

local instance : NormedAlgebra ℝ (G.Bounded →L[ℂ] G.Bounded) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : NormedAlgebra ℚ (G.Bounded →L[ℂ] G.Bounded) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

private theorem boundedWalkScaledBoundedPowerApply (t : ℝ) (n : ℕ) (f : G.Bounded) :
    ((t • G.boundedTransitionOperator) ^ n) f =
      (t ^ n) • ((G.boundedTransitionOperator ^ n) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, smul_apply, ih,
      G.boundedTransitionOperator.map_smul_of_tower, smul_smul]
    rw [pow_succ', pow_succ', mul_apply_eq_comp]

private theorem boundedWalkHasSumExpBounded (t : ℝ) (f : G.Bounded) (x : V) :
    HasSum (fun n ↦ (boundedWalkWeight t n : ℂ) *
      ((G.boundedTransitionOperator ^ n) f x))
      (NormedSpace.exp (t • G.boundedTransitionOperator) f x) := by
  have hs := ((lp.evalCLM ℂ (fun _ : V ↦ ℂ) ∞ x).comp
    (ContinuousLinearMap.apply ℂ G.Bounded f)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G.boundedTransitionOperator))
  change HasSum (fun n ↦ (n.factorial : ℝ)⁻¹ •
    (((t • G.boundedTransitionOperator) ^ n) f x))
    (NormedSpace.exp (t • G.boundedTransitionOperator) f x) at hs
  convert hs using 1
  ext n
  change _ = (n.factorial : ℝ)⁻¹ • (((t • G.boundedTransitionOperator) ^ n) f x)
  rw [G.boundedWalkScaledBoundedPowerApply]
  simp [boundedWalkWeight, Complex.real_smul, mul_assoc]

private theorem boundedWalkSummableWeightWalkBounded (t : ℝ) (ht : 0 ≤ t)
    (x : V) (f : G.Bounded) :
    Summable (fun p : ℕ × V ↦ (boundedWalkWeight t p.1 : ℂ) *
      (G.boundedWalkProbability p.1 x p.2 : ℂ) * f p.2) := by
  apply ((G.boundedWalkSummableWeightProbability t ht x).mul_right ‖f‖).of_norm_bounded
  intro p
  dsimp only [boundedWalkWeight]
  rw [norm_mul, norm_mul,
    Complex.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (pow_nonneg ht _)), Complex.norm_of_nonneg (G.boundedWalkProbabilityNonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm ENNReal.top_ne_zero f p.2)
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg ht _))
      (G.boundedWalkProbabilityNonneg _ _ _))

private theorem boundedWalkKernelEqExpBounded (t : ℝ≥0) (f : G.Bounded) (x : V) :
    G.boundedHeatOperator t f x =
      Real.exp (-(t : ℝ)) •
        NormedSpace.exp ((t : ℝ) • G.boundedTransitionOperator) f x := by
  rw [G.boundedHeatOperator_apply]
  have hrow (y : V) : (G.heatKernel t x y : ℂ) * f y * (G.mass y : ℂ) =
      (Real.exp (-(t : ℝ)) : ℂ) *
        ∑' n, (boundedWalkWeight t n : ℂ) *
          (G.boundedWalkProbability n x y : ℂ) * f y := by
    calc
      _ = ((G.heatKernel t x y * G.mass y : ℝ) : ℂ) * f y := by push_cast; ring
      _ = _ := by
        rw [G.boundedWalkHeatKernelMulMassEqSeries]
        push_cast
        rw [tsum_mul_right, mul_assoc]
  simp_rw [hrow]
  have he : (∑' n, ∑' y, (boundedWalkWeight t n : ℂ) *
      (G.boundedWalkProbability n x y : ℂ) * f y) =
      ∑' y, ∑' n, (boundedWalkWeight t n : ℂ) *
        (G.boundedWalkProbability n x y : ℂ) * f y :=
    (G.boundedWalkSummableWeightWalkBounded t t.2 x f).prod_symm.tsum_comm
  rw [tsum_mul_left, ← he, Complex.real_smul]
  congr 1
  calc
    _ = ∑' n, (boundedWalkWeight t n : ℂ) *
        ((G.boundedTransitionOperator ^ n) f x) := by
      apply tsum_congr
      intro n
      simp_rw [mul_assoc]
      rw [tsum_mul_left, G.boundedWalkTsumProbabilityMul]
    _ = _ := (G.boundedWalkHasSumExpBounded t f x).tsum_eq

end

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Bounded →L[ℂ] G.Bounded) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : NormedAlgebra ℚ (G.Bounded →L[ℂ] G.Bounded) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

private theorem real_smul_bounded_operator (t : ℝ) (A : G.Bounded →L[ℂ] G.Bounded) :
    t • A = (t : ℂ) • A := by
  ext u x
  change t • (A u x) = (t : ℂ) * A u x
  exact Complex.real_smul

/-- Factorization of the original bounded generator exponential through its transition. -/
theorem boundedExponential_eq_exp_transition (t : ℝ) :
    G.boundedExponential t =
      Real.exp (-t) • NormedSpace.exp (t • G.boundedTransitionOperator) := by
  unfold boundedExponential
  simp only [G.real_smul_bounded_operator]
  have h : (t : ℂ) • G.boundedLaplacianOperator =
      (-(t : ℂ)) • (1 : G.Bounded →L[ℂ] G.Bounded) +
        (t : ℂ) • G.boundedTransitionOperator := by
    simp only [boundedLaplacianOperator, ContinuousLinearMap.one_def]
    rw [smul_sub (t : ℂ) G.boundedTransitionOperator (ContinuousLinearMap.id ℂ G.Bounded),
      neg_smul (t : ℂ) (ContinuousLinearMap.id ℂ G.Bounded)]
    simp only [sub_eq_add_neg, add_comm]
  have hc : Commute ((-(t : ℂ)) • (1 : G.Bounded →L[ℂ] G.Bounded))
      ((t : ℂ) • G.boundedTransitionOperator) := by
    change _ * _ = _ * _
    ext u
    simp only [mul_apply_eq_comp, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_smul, smul_smul,
      mul_comm]
  rw [h, NormedSpace.exp_add_of_commute hc]
  have he : NormedSpace.exp ((-(t : ℂ)) • (1 : G.Bounded →L[ℂ] G.Bounded)) =
      (Real.exp (-t) : ℂ) • (1 : G.Bounded →L[ℂ] G.Bounded) := by
    simpa only [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ)
        (𝔸 := G.Bounded →L[ℂ] G.Bounded) (-(t : ℂ))).symm
  rw [he]
  ext u
  simp only [mul_apply_eq_comp, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- At every nonnegative time the existing kernel evolution equals the exponential of
its original bounded generator, on every bounded physical function. -/
theorem boundedHeatOperator_eq_exponential (t : ℝ≥0) :
    G.boundedHeatOperator t = G.boundedExponential (t : ℝ) := by
  rw [G.boundedExponential_eq_exp_transition]
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  exact G.boundedWalkKernelEqExpBounded t f x

end

end PAM.LocallyFiniteGraph.WeightedGraph
