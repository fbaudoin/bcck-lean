module
public import BCCK.SemigroupEnergyLimit

/-! # Local-time characterization of the actual completed energy domain

The contraction bound controls every time away from zero. A local positive-time
energy bound therefore gives genuine completed-domain membership. The already
proved exact limit identifies its energy, allowing a vanishing comparison error
to transfer domain membership and the exact value. No boundary support or
canonical part-form identification is assumed or concluded.
-/

@[expose] public section
open Set Filter
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupLocalEnergy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "W" => SemigroupClosedEnergy.Space T hc hcon hsym hadd hzero
local notation "j" => SemigroupClosedEnergy.inclusion T hc hcon hsym hadd hzero
local notation "E" => SemigroupClosedEnergy.energy T hc hcon hsym hadd hzero
local notation "Et" => SemigroupEnergyEstimates.finiteEnergy T

include hcon in
omit [CompleteSpace H] in
theorem finiteEnergy_le_norm (t : ℝ) (ht : 0 < t) (f : H) :
    Et t f ≤ 2*‖f‖^2/t := by
  apply (div_le_div_iff_of_pos_right ht).mpr
  have h := SemigroupDifferenceForm.bound T hcon t.toNNReal f
  change inner ℝ f (f-SourceSemigroupKernelSymmetry.extend T t f) ≤ _ at h
  simpa only [inner_sub_right] using h

/-- Only a genuine small-positive-time bound is needed for completed energy membership. -/
theorem mem_range_iff_local (f : H) :
    f ∈ Set.range j ↔ ∃ δ > 0, ∃ M : ℝ, ∀ t : ℝ, 0 < t → t < δ → Et t f ≤ M := by
  constructor
  · intro hf
    obtain ⟨M,hM⟩ := (SemigroupClosedEnergy.mem_range_iff_bounded
      T hc hcon hsym hadd hzero f).mp hf
    exact ⟨1,zero_lt_one,M,fun t ht _ ↦ hM t ht⟩
  · rintro ⟨δ,hδ,M,hM⟩
    apply (SemigroupClosedEnergy.mem_range_iff_bounded T hc hcon hsym hadd hzero f).mpr
    refine ⟨max M (2*‖f‖^2/δ),fun t ht ↦ ?_⟩
    by_cases htd : t < δ
    · exact (hM t ht htd).trans (le_max_left _ _)
    · exact (finiteEnergy_le_norm T hcon t ht f).trans
        ((div_le_div_of_nonneg_left (by positivity) hδ (le_of_not_gt htd)).trans
          (le_max_right _ _))

/-- A finite actual zero-time limit gives both genuine domain membership and exact energy. -/
theorem exists_of_limit (f : H) (L : ℝ)
    (hl : Tendsto (fun t : ℝ ↦ Et t f) (𝓝[>] 0) (𝓝 L)) :
    ∃ u : W, j u = f ∧ E u u = L := by
  have hb := hl.eventually (eventually_lt_nhds (lt_add_one L))
  obtain ⟨δ,hδ,hbδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  have hf : f ∈ Set.range j := (mem_range_iff_local T hc hcon hsym hadd hzero f).mpr
    ⟨δ,hδ,L+1,fun t ht htd ↦ (hbδ ⟨ht,htd⟩).le⟩
  obtain ⟨u,hu⟩ := hf
  refine ⟨u,hu,?_⟩
  have he := SemigroupEnergyLimit.tendsto_finiteEnergy T hc hcon hsym hadd hzero u
  rw [hu] at he
  exact tendsto_nhds_unique he hl
/-- Exact zero-time characterization of the actual completed form domain. -/
theorem mem_range_iff_exists_limit (f : H) :
    f ∈ Set.range j ↔ ∃ L : ℝ,
      Tendsto (fun t : ℝ ↦ Et t f) (𝓝[>] 0) (𝓝 L) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨E u u,SemigroupEnergyLimit.tendsto_finiteEnergy T hc hcon hsym hadd hzero u⟩
  · rintro ⟨L,hL⟩
    obtain ⟨u,hu,_⟩ := exists_of_limit T hc hcon hsym hadd hzero f L hL
    exact ⟨u,hu⟩

/-- A proved vanishing comparison error transfers membership and the exact limiting energy. -/
theorem exists_of_difference_limit (f : H) (a : ℝ → ℝ) (L : ℝ)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 L))
    (hd : Tendsto (fun t : ℝ ↦ Et t f-a t) (𝓝[>] 0) (𝓝 0)) :
    ∃ u : W, j u = f ∧ E u u = L := by
  apply exists_of_limit T hc hcon hsym hadd hzero f L
  have he := hd.add ha
  simpa only [sub_add_cancel,zero_add] using he
end BCCK.SemigroupLocalEnergy
