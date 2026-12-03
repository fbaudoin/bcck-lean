module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Genuine L¹∩L² density on the original measure

The density argument following BCCK `def:fractional-laplacian` does not require
finite total volume. Simple L² functions have finite-measure support and are
integrable; their actual L² density supplies the required test class.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace BCCK.L2TestDensity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The L² classes with integrable representatives are dense, on any original measure. -/
theorem dense_integrable : Dense {u : Lp ℝ 2 μ | Integrable (u : X → ℝ) μ} := by
  apply (Lp.simpleFunc.dense (E := ℝ) (p := 2) (μ := μ) (by norm_num)).mono
  intro u hu
  let f : Lp.simpleFunc ℝ 2 μ := ⟨u, hu⟩
  have hi : Integrable (Lp.simpleFunc.toSimpleFunc f) μ :=
    (SimpleFunc.memLp_iff_integrable (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp (Lp.simpleFunc.memLp f)
  exact hi.congr (Lp.simpleFunc.toSimpleFunc_eq_toFun f)

end BCCK.L2TestDensity
