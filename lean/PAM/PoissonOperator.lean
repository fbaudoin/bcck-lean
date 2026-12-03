module

public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Poisson-weighted powers of a bounded operator

This operator-series result has no graph or covariance hypothesis. It supplies
the exact rate-one normalization used by the graph's independent Poisson sample.
-/

@[expose] public section

open scoped NNReal

noncomputable section

namespace PAM.PoissonOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Real scaling of a complex-linear operator commutes with every iterate on a vector. -/
theorem scaled_pow_apply (A : E →L[ℂ] E) (t : ℝ) (n : ℕ) (u : E) :
    ((t • A) ^ n) u = t ^ n • ((A ^ n) u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, smul_apply, ih, A.map_smul_of_tower, smul_smul]
    rw [pow_succ', pow_succ', mul_apply_eq_comp]

local instance : NormedAlgebra ℝ (E →L[ℂ] E) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

/-- Exact Poisson-weighted operator series, with convergence proved by the exponential series. -/
theorem hasSum (A : E →L[ℂ] E) (t : ℝ) (u : E) :
    HasSum (fun n : ℕ ↦ (Real.exp (-t) * t ^ n / n.factorial) • ((A ^ n) u))
      (Real.exp (-t) • NormedSpace.exp (t • A) u) := by
  have hs := (ContinuousLinearMap.apply ℂ E u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have hs' := hs.const_smul (Real.exp (-t))
  convert hs' using 1
  · ext n
    change _ = Real.exp (-t) • ((n.factorial : ℝ)⁻¹ • (((t • A) ^ n) u))
    rw [scaled_pow_apply, smul_smul, smul_smul]
    congr 1
    ring
  · rfl

end PAM.PoissonOperator
