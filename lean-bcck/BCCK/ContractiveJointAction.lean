module
public import Mathlib.Analysis.Normed.Operator.Bilinear
/-!
# Joint action continuity of a strongly continuous contraction family

The contraction estimate controls the changing vector; the actual strong orbit
controls the changing parameter. No operator-norm continuity premise is used.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BCCK.ContractiveJointAction
variable {A E : Type*} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem continuous (T : A → E →L[ℝ] E) (hT : ∀ a, ‖T a‖ ≤ 1)
    (hc : ∀ u, Continuous (fun a ↦ T a u)) :
    Continuous (fun q : A × E ↦ T q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp
    (continuous_snd.continuousAt (x := q)).tendsto
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    (((hc q.2).comp continuous_fst).continuousAt (x := q)).tendsto
  have hsum := h₁.add h₂
  simp only [zero_add] at hsum
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) _ hsum
  apply Eventually.of_forall
  intro w
  calc ‖T w.1 w.2-T q.1 q.2‖ ≤ ‖T w.1 w.2-T w.1 q.2‖+‖T w.1 q.2-T q.1 q.2‖ :=
         norm_sub_le_norm_sub_add_norm_sub _ _ _
       _ ≤ ‖w.2-q.2‖+‖T w.1 q.2-T q.1 q.2‖ := by
         rw [← map_sub]
         exact add_le_add ((T w.1).le_opNorm _ |>.trans (by
           simpa only [one_mul] using mul_le_mul_of_nonneg_right (hT w.1) (norm_nonneg (w.2-q.2)))) le_rfl
end BCCK.ContractiveJointAction
