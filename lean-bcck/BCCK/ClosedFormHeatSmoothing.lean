module
public import BCCK.ClosedFormAssociation
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Positive-time smoothing into the actual associated closed form -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.ClosedFormHeatSmoothing

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)

local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "ri" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "rs" => SymmetricSemigroupResolvent.inner_operator T hc hcon hsym
local notation "rn" => SemigroupClosedEnergy.coreSign T hc hcon hsym hadd hzero
local notation "D" => SymmetricResolventOperator.domain R
local notation "A" => SymmetricResolventOperator.operator R ri
local notation "E" => ResolventForm.energy R ri
local notation "B" => SemigroupCoreContraction.coreAction T hc hcon hadd
local notation "W" => SemigroupClosedEnergy.Space T hc hcon hsym hadd hzero

private theorem core_bound (t : ℝ≥0) (ht : 0 < t) (u : D) :
    E (B t u) (B t u) ≤ ‖(u : H)‖^2 / (2 * (t : ℝ)) := by
  let G : ℝ → ℝ := fun s ↦ ‖P s (u : H)‖^2 + 2 * s * E (B t u) (B t u)
  have hGc : Continuous G := by
    have hPC : Continuous (fun s : ℝ ↦ P s (u : H)) := (hc _).comp continuous_real_toNNReal
    exact (hPC.norm.pow 2).add ((continuous_const.mul continuous_id).mul continuous_const)
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt G (2 * E (B t u) (B t u) - 2 * E (B s.toNNReal u) (B s.toNNReal u)) s := by
    have h := SemigroupResolventEvolution.hasDerivAt_evolution_resolvent T hc hcon hadd s hs
      (SymmetricResolventOperator.preimage R ri u)
    rw [SymmetricResolventOperator.resolvent_preimage] at h
    have he : P s (u : H) - P s (SymmetricResolventOperator.preimage R ri u) =
        A (B s.toNNReal u) := by
      rw [SemigroupCoreContraction.operator_coreAction T hc hcon hsym hadd hzero,
        SymmetricResolventOperator.operator_apply, map_sub]
      rfl
    rw [he] at h
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * E (B t u) (B t u))
        (2 * E (B t u) (B t u)) s := by
      simpa only [id, mul_one] using ((hasDerivAt_id s).const_mul 2).mul_const (E (B t u) (B t u))
    convert h.norm_sq.add hlin using 1
    have hE : E (B s.toNNReal u) (B s.toNNReal u) =
        -inner ℝ (P s (u : H)) (A (B s.toNNReal u)) := by
      rw [ResolventForm.energy, real_inner_comm]
      rfl
    rw [hE]
    ring
  have hanti : AntitoneOn G (Icc 0 (t : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hGc.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hle : s.toNNReal ≤ t := by
        exact Real.toNNReal_le_iff_le_coe.mpr hs.2.le
      have hB : B (t - s.toNNReal) (B s.toNNReal u) = B t u := by
        apply Subtype.ext
        change T (t - s.toNNReal) (T s.toNNReal (u : H)) = T t (u : H)
        have hh := DFunLike.congr_fun (hadd (t-s.toNNReal) s.toNNReal) (u : H)
        simpa only [tsub_add_cancel_of_le hle, ContinuousLinearMap.comp_apply] using hh
      have hmon := SemigroupCoreContraction.energy_action_le T hc hcon hsym hadd hzero
        (t-s.toNNReal) (B s.toNNReal u)
      rw [hB] at hmon
      rw [(hd s hs.1).deriv]
      linarith
  have hh := hanti (show (0 : ℝ) ∈ Icc 0 (t : ℝ) from ⟨le_rfl,t.coe_nonneg⟩)
    (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨t.coe_nonneg,le_rfl⟩) t.coe_nonneg
  have he : P 0 (u : H) = (u : H) := by
    simp only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero,
      hzero, ContinuousLinearMap.id_apply]
  change ‖P t (u : H)‖^2 + 2 * (t : ℝ) * E (B t u) (B t u) ≤
    ‖P 0 (u : H)‖^2 + 2 * 0 * E (B t u) (B t u) at hh
  rw [he] at hh
  apply (le_div_iff₀ (by exact mul_pos two_pos (show 0 < (t : ℝ) from ht))).mpr
  nlinarith [sq_nonneg ‖P t (u : H)‖]

include hc hcon hsym hadd hzero in
private theorem finite_bound (t : ℝ≥0) (ht : 0 < t) {s : ℝ} (hs : 0 < s) (f : H) :
    SemigroupEnergyEstimates.finiteEnergy T s (T t f) ≤ ‖f‖^2 / (2 * (t : ℝ)) := by
  have hclosed : IsClosed {f : H | SemigroupEnergyEstimates.finiteEnergy T s (T t f) ≤
      ‖f‖^2 / (2 * (t : ℝ))} := by
    apply isClosed_le
    · unfold SemigroupEnergyEstimates.finiteEnergy
      fun_prop
    · fun_prop
  have hsub : Set.range R ⊆ {f : H | SemigroupEnergyEstimates.finiteEnergy T s (T t f) ≤
      ‖f‖^2 / (2 * (t : ℝ))} := by
    rintro _ ⟨a,rfl⟩
    let u : D := ⟨R a,⟨a,rfl⟩⟩
    exact (SemigroupEnergyEstimates.core_finiteEnergy_le T hc hcon hsym hadd hzero s hs
      (B t u)).trans (core_bound T hc hcon hsym hadd hzero t ht u)
  have hdr := SymmetricSemigroupResolvent.denseRange_operator T hc hcon hsym hadd hzero
  have hAll := closure_minimal hsub hclosed
  rw [hdr.closure_eq] at hAll
  exact hAll (Set.mem_univ f)

variable (j : V →L[ℝ] H) (hj : Function.Injective j)
  (hassoc : ∀ f a : H, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)

include hc hcon hsym hadd hzero hassoc in
theorem exists_form (t : ℝ≥0) (ht : 0 < t) (f : H) :
    ∃ u : V, j u = T t f ∧ ClosedFormAssociation.energy j u u ≤ ‖f‖^2 / (2 * (t : ℝ)) := by
  have hM : 0 ≤ ‖f‖^2 / (2 * (t : ℝ)) := by positivity
  obtain ⟨u,hu,hE⟩ := SemigroupClosedEnergy.exists_of_finiteEnergy_bound
    T hc hcon hsym hadd hzero (T t f) (‖f‖^2 / (2 * (t : ℝ))) hM
      (fun s hs ↦ finite_bound T hc hcon hsym hadd hzero t ht hs f)
  refine ⟨ClosedFormAssociation.completedIsometry j T hc hcon hadd hzero hassoc hsym u,
    (ClosedFormAssociation.completed_ambient j T hc hcon hadd hzero hassoc hsym u).trans hu, ?_⟩
  rw [ClosedFormAssociation.completed_energy]
  exact hE

/-- The literal original semigroup factors through the associated form for positive time. -/
def lift (t : ℝ≥0) (ht : 0 < t) : H →L[ℝ] V := by
  let v : H → V := fun f ↦ (exists_form T hc hcon hsym hadd hzero j hassoc t ht f).choose
  have hv (f : H) : j (v f) = T t f :=
    (exists_form T hc hcon hsym hadd hzero j hassoc t ht f).choose_spec.1
  let L : H →ₗ[ℝ] V :=
    { toFun := v
      map_add' := fun f g ↦ hj (by rw [hv, map_add j, hv, hv, map_add])
      map_smul' := fun a f ↦ hj (by rw [hv, map_smul j, hv, map_smul]; rfl) }
  let C := Real.sqrt (1 + (2 * (t : ℝ))⁻¹)
  refine L.mkContinuous C (fun f ↦ ?_)
  change ‖v f‖ ≤ C * ‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  have hsq : ‖v f‖^2 = ‖j (v f)‖^2 + ClosedFormAssociation.energy j (v f) (v f) := by
    simp only [ClosedFormAssociation.energy,real_inner_self_eq_norm_sq]
    ring
  rw [hsq, hv, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + (2 * (t : ℝ))⁻¹)]
  have he := (exists_form T hc hcon hsym hadd hzero j hassoc t ht f).choose_spec.2
  change ClosedFormAssociation.energy j (v f) (v f) ≤ _ at he
  calc
    _ ≤ ‖f‖^2 + ‖f‖^2 / (2 * (t : ℝ)) :=
      add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hcon t f)) he
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem comp_lift (t : ℝ≥0) (ht : 0 < t) :
    j.comp (lift T hc hcon hsym hadd hzero j hj hassoc t ht) = T t := by
  ext f
  exact (exists_form T hc hcon hsym hadd hzero j hassoc t ht f).choose_spec.1

theorem energy_lift_le (t : ℝ≥0) (ht : 0 < t) (f : H) :
    ClosedFormAssociation.energy j (lift T hc hcon hsym hadd hzero j hj hassoc t ht f)
      (lift T hc hcon hsym hadd hzero j hj hassoc t ht f) ≤ ‖f‖^2 / (2 * (t : ℝ)) :=
  (exists_form T hc hcon hsym hadd hzero j hassoc t ht f).choose_spec.2

end BCCK.ClosedFormHeatSmoothing
