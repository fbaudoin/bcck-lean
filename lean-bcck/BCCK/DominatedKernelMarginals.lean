module
public import BCCK.DominatedKernelL2

/-! # Actual killed-transition marginal bounds without killed symmetry

The joint measure of a subprobability kernel has first marginal dominated by μ.
Domination by the original mass-one symmetric heat rows derives the second
marginal bound by Tonelli on the original possibly infinite measure. Neither
killed reversibility nor a supplied invariant-measure premise is used.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.DominatedKernelMarginals
variable {X : Type*} [MeasurableSpace X]
  (μ : Measure X) [SFinite μ] (κ : Kernel X X) [IsSFiniteKernel κ]

include μ in
theorem fst_le (hmass : ∀ x, κ x univ ≤ 1) : (μ ⊗ₘ κ).map Prod.fst ≤ μ := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply measurable_fst hA]
  have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set X) := by ext q; simp
  rw [he]
  rw [Measure.compProd_apply_prod hA MeasurableSet.univ]
  calc
    _ ≤ ∫⁻ _x in A, (1 : ℝ≥0∞) ∂μ := lintegral_mono hmass
    _ = _ := by simp

variable (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
  (hn : ∀ x y, 0 ≤ K x y) (hmass : ∀ x, (∫ y, K x y ∂μ) = 1)
  (hsym : ∀ x y, K x y = K y x)

include hK hn hmass hsym in
theorem snd_le (hdom : ∀ x, κ x ≤ HeatL2Operator.rowMeasure μ K x) :
    (μ ⊗ₘ κ).map Prod.snd ≤ μ := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply measurable_snd hA]
  have he : Prod.snd ⁻¹' A = (univ : Set X) ×ˢ A := by ext q; simp
  rw [he]
  rw [Measure.compProd_apply_prod MeasurableSet.univ hA, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ x, HeatL2Operator.rowMeasure μ K x A ∂μ :=
      lintegral_mono (fun x ↦ hdom x A)
    _ = ∫⁻ x, ∫⁻ y in A, ENNReal.ofReal (K x y) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      exact withDensity_apply _ hA
    _ = ∫⁻ y in A, ∫⁻ x, ENNReal.ofReal (K x y) ∂μ ∂μ :=
      lintegral_lintegral_swap hK.ennreal_ofReal.aemeasurable
    _ = μ A := by
      simp only [HeatL2Operator.lintegral_kernel_column μ K hn hmass hsym]
      simp
end BCCK.DominatedKernelMarginals
