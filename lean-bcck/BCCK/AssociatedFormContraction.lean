module
public import BCCK.ClosedFormHeatSmoothing
public import BCCK.SemigroupDifferenceForm

/-! # Contraction of the genuine heat action in the original form norm -/

@[expose] public section
open Set
open scoped NNReal
noncomputable section

namespace BCCK.AssociatedFormContraction

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : Function.Injective j)
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)

local notation "E" => ClosedFormAssociation.energy j

include hj hc hcon hsym hadd hzero hassoc in
theorem finite_energy_le (s : ℝ) (hs : 0 < s) (u : V) :
    SemigroupEnergyEstimates.finiteEnergy T s (j u) ≤ E u u := by
  obtain ⟨v,hv⟩ := ClosedFormAssociation.surjective_completedIsometry
    j T hc hcon hadd hzero hassoc hsym hj u
  rw [← hv, ClosedFormAssociation.completed_ambient, ClosedFormAssociation.completed_energy]
  exact SemigroupClosedEnergy.finiteEnergy_le T hc hcon hsym hadd hzero s hs v

include hj hc hcon hsym hadd hzero hassoc in
theorem finite_bound (t : ℝ≥0) (s : ℝ) (hs : 0 < s) (u : V) :
    SemigroupEnergyEstimates.finiteEnergy T s (T t (j u)) ≤ E u u := by
  apply le_trans _ (finite_energy_le j hj T hc hcon hsym hadd hzero hassoc s hs u)
  unfold SemigroupEnergyEstimates.finiteEnergy
  apply div_le_div_of_nonneg_right _ hs.le
  simpa only [SemigroupDifferenceForm.form, LinearMap.mk₂_apply,inner_sub_right,
    SourceSemigroupKernelSymmetry.extend] using
    SemigroupDifferenceForm.action_le T hcon hsym hadd s.toNNReal t (j u)

include hj hc hcon hsym hadd hzero hassoc in
/-- The associated heat evolution maps every original form vector into the form
domain with energy contraction. -/
theorem exists_contract (t : ℝ≥0) (u : V) :
    ∃ v : V, j v = T t (j u) ∧ E v v ≤ E u u := by
  have hnonneg : 0 ≤ E u u := (SemigroupClosedEnergy.finiteEnergy_nonneg T hcon 1
    one_pos (T t (j u))).trans (finite_bound j hj T hc hcon hsym hadd hzero hassoc t 1 one_pos u)
  obtain ⟨w,hw,hE⟩ := SemigroupClosedEnergy.exists_of_finiteEnergy_bound
    T hc hcon hsym hadd hzero (T t (j u)) (E u u) hnonneg
      (fun s hs ↦ finite_bound j hj T hc hcon hsym hadd hzero hassoc t s hs u)
  refine ⟨ClosedFormAssociation.completedIsometry j T hc hcon hadd hzero hassoc hsym w,
    (ClosedFormAssociation.completed_ambient j T hc hcon hadd hzero hassoc hsym w).trans hw, ?_⟩
  rw [ClosedFormAssociation.completed_energy]
  exact hE

include hj in
/-- The actual form-vector lift is fixed uniquely by the original inclusion. -/
def action (t : ℝ≥0) (u : V) : V :=
  (exists_contract j hj T hc hcon hsym hadd hzero hassoc t u).choose

theorem ambient_action (t : ℝ≥0) (u : V) :
    j (action j hj T hc hcon hsym hadd hzero hassoc t u) = T t (j u) :=
  (exists_contract j hj T hc hcon hsym hadd hzero hassoc t u).choose_spec.1

theorem energy_action (t : ℝ≥0) (u : V) :
    E (action j hj T hc hcon hsym hadd hzero hassoc t u)
      (action j hj T hc hcon hsym hadd hzero hassoc t u) ≤ E u u :=
  (exists_contract j hj T hc hcon hsym hadd hzero hassoc t u).choose_spec.2

theorem norm_action (t : ℝ≥0) (u : V) :
    ‖action j hj T hc hcon hsym hadd hzero hassoc t u‖ ≤ ‖u‖ := by
  let v := action j hj T hc hcon hsym hadd hzero hassoc t u
  have hv : ‖v‖^2 = ‖j v‖^2 + E v v := by
    simp only [ClosedFormAssociation.energy,real_inner_self_eq_norm_sq]
    ring
  have hu : ‖u‖^2 = ‖j u‖^2 + E u u := by
    simp only [ClosedFormAssociation.energy,real_inner_self_eq_norm_sq]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖v‖^2 ≤ ‖u‖^2
  rw [hv,hu,show j v = T t (j u) from ambient_action j hj T hc hcon hsym hadd hzero hassoc t u]
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcon t _))
    (energy_action j hj T hc hcon hsym hadd hzero hassoc t u)

end BCCK.AssociatedFormContraction
