module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The actual ordinary power integral on a source lag window -/

@[expose] public section
open MeasureTheory

namespace BCCK.SourceIncrementLagIntegral

theorem integral (s t e : ℝ) (he : -1 < e) :
    (∫ u in s..t, (t-u)^e) = (t-s)^(e+1)/(e+1) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun u : ℝ ↦ u^e) t,sub_self,
    integral_rpow (Or.inl he),Real.zero_rpow (show e+1 ≠ 0 by linarith),sub_zero]

end BCCK.SourceIncrementLagIntegral
