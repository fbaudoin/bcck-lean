module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Real L² pairing of unconditional finite-set limits

The supplied `HasSum` is the net over all finite subsets, not a limit along an
enumeration. Pairing with a fixed real L² element identifies an unconditional
scalar sum and its value. Component identities and cancellation of an offset
are explicit hypotheses. No stochastic integral, mean, or covariance identity
is constructed here. The measure need not be a probability measure.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace PAM.L2Pairing

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The real L² inner product is the integral of the pointwise product. -/
theorem inner_eq_integral_mul (X Z : Lp ℝ 2 μ) :
    inner ℝ X Z = ∫ ω, X ω * Z ω ∂μ := by
  simp only [L2.inner_def, Real.inner_apply]

/-- Products of the chosen real L² representatives are genuinely integrable. -/
theorem integrable_mul (X Z : Lp ℝ 2 μ) :
    Integrable (fun ω ↦ X ω * Z ω) μ := by
  simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) X Z

/-- Continuous pairing transports the actual unconditional L² sum. -/
theorem hasSum_integral_mul (X : ι → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ)
    (hsum : HasSum X S) :
    HasSum (fun i ↦ ∫ ω, X i ω * Z ω ∂μ) (∫ ω, S ω * Z ω ∂μ) := by
  simpa only [innerSL_apply_apply, inner_eq_integral_mul, mul_comm] using
    (innerSL ℝ Z).hasSum hsum

/-- Explicit component pairing identities identify the scalar series and value. -/
theorem hasSum_integral_mul_of_component (X : ι → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ)
    (a : ι → ℝ) (hsum : HasSum X S)
    (hcomp : ∀ i, (∫ ω, X i ω * Z ω ∂μ) = a i) :
    HasSum a (∫ ω, S ω * Z ω ∂μ) := by
  simpa only [hcomp] using hasSum_integral_mul X S Z hsum

/-- Unconditional scalar convergence gives absolute convergence, with no ordering. -/
theorem summable_abs_of_component (X : ι → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ)
    (a : ι → ℝ) (hsum : HasSum X S)
    (hcomp : ∀ i, (∫ ω, X i ω * Z ω ∂μ) = a i) :
    Summable (fun i ↦ |a i|) :=
  (hasSum_integral_mul_of_component X S Z a hsum hcomp).summable.abs

/-- The scalar `tsum` has the supplied L² limit's pairing as its actual value. -/
theorem tsum_eq_integral_mul_of_component (X : ι → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ)
    (a : ι → ℝ) (hsum : HasSum X S)
    (hcomp : ∀ i, (∫ ω, X i ω * Z ω ∂μ) = a i) :
    (∑' i, a i) = ∫ ω, S ω * Z ω ∂μ :=
  (hasSum_integral_mul_of_component X S Z a hsum hcomp).tsum_eq

/-- Pairing each finite L² sum agrees with the finite scalar sum. This avoids
assuming pointwise equality of arbitrary quotient representatives. -/
theorem integral_mul_finset_sum (X : ι → Lp ℝ 2 μ) (Z : Lp ℝ 2 μ) (F : Finset ι) :
    (∫ ω, (∑ i ∈ F, X i) ω * Z ω ∂μ) =
      ∑ i ∈ F, ∫ ω, X i ω * Z ω ∂μ := by
  simp only [← inner_eq_integral_mul, sum_inner]

/-- The net of finite L² sums paired with `Z` converges over all finite subsets. -/
theorem tendsto_integral_mul_finset_sum (X : ι → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ)
    (hsum : HasSum X S) :
    Tendsto (fun F : Finset ι ↦ ∫ ω, (∑ i ∈ F, X i) ω * Z ω ∂μ)
      atTop (𝓝 (∫ ω, S ω * Z ω ∂μ)) := by
  simpa only [integral_mul_finset_sum, HasSum, SummationFilter.unconditional_filter] using
    hasSum_integral_mul X S Z hsum

/-- Subtraction of an L² offset is legitimate under the integral because both
products are integrable. -/
theorem integral_mul_sub (U D Z : Lp ℝ 2 μ) :
    (∫ ω, (U-D) ω * Z ω ∂μ) =
      (∫ ω, U ω * Z ω ∂μ) - ∫ ω, D ω * Z ω ∂μ := by
  simp only [← inner_eq_integral_mul, inner_sub_left]

/-- If the L² series sums to `U-D`, a supplied vanishing pairing for `D` identifies
its scalar value with the uncentered pairing of `U`. This does not deduce the
vanishing hypothesis from an unformalized expectation-zero argument. -/
theorem hasSum_integral_mul_of_component_sub (X : ι → Lp ℝ 2 μ)
    (U D Z : Lp ℝ 2 μ) (a : ι → ℝ) (hsum : HasSum X (U-D))
    (hcomp : ∀ i, (∫ ω, X i ω * Z ω ∂μ) = a i)
    (hzero : (∫ ω, D ω * Z ω ∂μ) = 0) :
    HasSum a (∫ ω, U ω * Z ω ∂μ) := by
  simpa only [integral_mul_sub, hzero, sub_zero] using
    hasSum_integral_mul_of_component X (U-D) Z a hsum hcomp

end

end PAM.L2Pairing
