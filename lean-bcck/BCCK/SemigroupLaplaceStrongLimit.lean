module
public import BCCK.SymmetricSemigroupResolvent
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual vectorwise Laplace operators preserve strong positive-time limits

Original continuous contraction orbits give weighted Bochner measurability and
an integrable exponential envelope. No operator-norm integration is assumed,
and the value at time zero need not be the ambient identity.
-/
@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace BCCK.SemigroupLaplaceStrongLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H) (Tn : ℕ → ℝ≥0 → H →L[ℝ] H)
  (ct : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (ctn : ∀ n f, Continuous (fun t : ℝ≥0 ↦ Tn n t f))
  (hb : ∀ t f, ‖T t f‖ ≤ ‖f‖) (hbn : ∀ n t f, ‖Tn n t f‖ ≤ ‖f‖)
  (hl : ∀ t : ℝ≥0, 0 < t → ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)))
include ct ctn hb hbn hl in
omit [CompleteSpace H] in
/-- Positive-time strong convergence gives actual vectorwise Laplace convergence. -/
theorem tendsto (f : H) :
    Tendsto (fun n ↦ SymmetricSemigroupResolvent.operator (Tn n) (ctn n) (hbn n) f)
      atTop (𝓝 (SymmetricSemigroupResolvent.operator T ct hb f)) := by
  change Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), SymmetricSemigroupResolvent.weighted (Tn n) f t)
    atTop (𝓝 (∫ t in Ioi (0 : ℝ), SymmetricSemigroupResolvent.weighted T f t))
  apply tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-t)*‖f‖)
  · intro n
    exact (SymmetricSemigroupResolvent.continuous_weighted (Tn n) (ctn n) f).aestronglyMeasurable
  · exact (integrableOn_exp_neg_Ioi 0).mul_const ‖f‖
  · intro n
    filter_upwards with t
    simp only [SymmetricSemigroupResolvent.weighted,SourceSemigroupKernelSymmetry.extend,
      norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hbn n t.toNNReal f) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hl t.toNNReal (Real.toNNReal_pos.mpr ht) f).const_smul (Real.exp (-t))
end BCCK.SemigroupLaplaceStrongLimit
