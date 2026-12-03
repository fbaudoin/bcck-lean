module
public import BCCK.AssociatedFormContraction

/-! # Quantitative continuity at time zero in the actual associated form -/

@[expose] public section
open scoped NNReal InnerProductSpace
noncomputable section

namespace BCCK.ClosedFormHeatDifference

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
  (j : V →L[ℝ] H) (hj : Function.Injective j)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)

local notation "E" => ClosedFormAssociation.energy j
local notation "L" => ClosedFormHeatSmoothing.lift T hc hcon hsym hadd hzero j hj hassoc
local notation "A" => AssociatedFormContraction.action j hj T hc hcon hsym hadd hzero hassoc

include hc hcon hsym hadd hzero hj hassoc in
theorem lift_energy_le (t : ℝ≥0) (ht : 0 < t) (u : V) :
    E (L t ht (j u)) (L t ht (j u)) ≤ E u u := by
  have h : L t ht (j u) = A t u := by
    apply hj
    rw [AssociatedFormContraction.ambient_action]
    exact DFunLike.congr_fun
      (ClosedFormHeatSmoothing.comp_lift T hc hcon hsym hadd hzero j hj hassoc t ht) (j u)
  rw [h]
  exact AssociatedFormContraction.energy_action j hj T hc hcon hsym hadd hzero hassoc t u

include hc hcon hsym hadd hzero hj hassoc in
theorem square_norm_difference_le (t : ℝ≥0) (ht : 0 < t) (u : V) :
    ‖T t (j u) - j u‖^2 ≤ 2 * (t : ℝ) * E u u := by
  have h := AssociatedFormContraction.finite_energy_le j hj T hc hcon hsym hadd hzero hassoc t
    (show (0:ℝ) < t from ht) u
  unfold SemigroupEnergyEstimates.finiteEnergy at h
  rw [SourceSemigroupKernelSymmetry.extend_coe, real_inner_self_eq_norm_sq,
    div_le_iff₀ (show (0:ℝ) < t from ht)] at h
  have hg := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcon t (j u))
  rw [norm_sub_sq_real,← real_inner_comm (T t (j u)) (j u)]
  linarith

omit [CompleteSpace H] [CompleteSpace V] in
theorem energy_sub_le (hn : ∀ v : V, 0 ≤ E v v) (u v : V) :
    E (u-v) (u-v) ≤ 2 * E u u + 2 * E v v := by
  have hp : E (u-v) (u-v) + E (u+v) (u+v) = 2 * E u u + 2 * E v v := by
    simp only [ClosedFormAssociation.energy, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, map_sub, map_add]
    ring
  linarith [hn (u+v)]

end BCCK.ClosedFormHeatDifference
