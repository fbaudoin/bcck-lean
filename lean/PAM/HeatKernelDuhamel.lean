module

public import PAM.HeatKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Deterministic first-step identities for the original heat kernel

The transition-mass kernel is the existing physical kernel multiplied by its original
target mass. Its original finite transition row gives the integrating-factor equation.
The all-real exponential extension permits ordinary calculus; probabilistic conclusions
are not asserted here.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The physical heat kernel weighted by the original target mass. -/
def heatTransitionKernel (t : ℝ) (x y : V) : ℝ :=
  G.heatKernel t x y * G.mass y

/-- The original normalized finite transition row acting in the first vertex. -/
def heatTransitionRow (t : ℝ) (x y : V) : ℝ :=
  ∑ z ∈ G.neighbors x, G.transition x z * G.heatTransitionKernel t z y

/-- The transition-mass kernel is nonnegative at nonnegative times. -/
theorem heatTransitionKernel_nonneg (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    0 ≤ G.heatTransitionKernel t x y :=
  mul_nonneg (G.heatKernel_nonneg t ht x y) (G.mass_pos y).le

/-- The original transition row of the kernel is nonnegative at nonnegative times. -/
theorem heatTransitionRow_nonneg (t : ℝ) (ht : 0 ≤ t) (x y : V) :
    0 ≤ G.heatTransitionRow t x y :=
  Finset.sum_nonneg (fun z _ ↦ mul_nonneg (G.transition_nonneg x z)
    (G.heatTransitionKernel_nonneg t ht z y))

/-- The transition-mass kernel starts at the Kronecker delta. -/
theorem heatTransitionKernel_zero (x y : V) :
    G.heatTransitionKernel 0 x y = if x = y then 1 else 0 := by
  classical
  rw [heatTransitionKernel, G.heatKernel_zero]
  split_ifs <;> simp [show G.mass y ≠ 0 from (G.mass_pos y).ne']

/-- Each transition-mass coefficient is continuous on the all-real exponential extension. -/
theorem continuous_heatTransitionKernel (x y : V) :
    Continuous (fun t ↦ G.heatTransitionKernel t x y) :=
  (G.continuous_heatKernel x y).mul continuous_const

/-- Every finite transition-row coefficient is continuous in time. -/
theorem continuous_heatTransitionRow (x y : V) :
    Continuous (fun t ↦ G.heatTransitionRow t x y) := by
  exact continuous_finsetSum _ (fun z _ ↦
    continuous_const.mul (G.continuous_heatTransitionKernel z y))

/-- The original transition-mass coefficients satisfy the physical graph heat equation. -/
theorem heatTransitionKernel_hasDerivAt (x y : V) (t : ℝ) :
    HasDerivAt (fun s ↦ G.heatTransitionKernel s x y)
      (G.heatTransitionRow t x y - G.heatTransitionKernel t x y) t := by
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (G.heatKernelComplex_hasDerivAt x y t)).mul_const (G.mass y)
  convert h using 1
  · rfl
  · simp only [Complex.reCLM_apply, G.laplacian_eq_transitionAction_sub,
      transitionAction, Complex.sub_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [heatTransitionRow, heatTransitionKernel, heatKernel, heatKernelComplex,
      sub_mul, Finset.sum_mul, mul_assoc]

/-- The transition-mass kernel equals its initial delta plus the integrated generator. -/
theorem heatTransitionKernel_eq_delta_add_integral (t : ℝ) (x y : V) :
    G.heatTransitionKernel t x y = (if x = y then 1 else 0) +
      ∫ r in (0 : ℝ)..t, G.heatTransitionRow r x y - G.heatTransitionKernel r x y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ G.heatTransitionKernel_hasDerivAt x y r)
    (((G.continuous_heatTransitionRow x y).sub
      (G.continuous_heatTransitionKernel x y)).intervalIntegrable 0 t)
  rw [G.heatTransitionKernel_zero] at h
  linarith

private theorem integratingFactor_hasDerivAt (x y : V) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp s * G.heatTransitionKernel s x y)
      (Real.exp t * G.heatTransitionRow t x y) t := by
  convert (Real.hasDerivAt_exp t).mul (G.heatTransitionKernel_hasDerivAt x y t) using 1
  ring

/-- The first-step formula uses the original row, target mass, and rate-one factor.
It holds for the all-real exponential extension; at nonnegative time it is the
deterministic kernel identity used in manuscript `lem:covariance-test`. -/
theorem heatTransitionKernel_firstStep (t : ℝ) (x y : V) :
    G.heatTransitionKernel t x y = Real.exp (-t) * (if x = y then 1 else 0) +
      ∫ r in (0 : ℝ)..t, Real.exp (-(t - r)) * G.heatTransitionRow r x y := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ G.integratingFactor_hasDerivAt x y r)
    ((Real.continuous_exp.mul (G.continuous_heatTransitionRow x y)).intervalIntegrable 0 t)
  rw [Real.exp_zero, one_mul, G.heatTransitionKernel_zero] at h
  have he (r : ℝ) : Real.exp (-(t - r)) = Real.exp (-t) * Real.exp r := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [he, mul_assoc]
  rw [intervalIntegral.integral_const_mul, h]
  have ht : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_sub, ← mul_assoc, ht, one_mul]
  ring

end

end PAM.LocallyFiniteGraph.WeightedGraph
