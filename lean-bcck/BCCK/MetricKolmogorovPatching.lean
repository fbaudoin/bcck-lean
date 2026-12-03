module
public import BCCK.MetricKolmogorovModification
public import Mathlib.Topology.DenseEmbedding

/-! # Countable overlap agreement and a genuine single patched modification

Continuous modifications agree almost surely everywhere on separable overlaps
by countably many original fixed-parameter equalities. The literal least-cover
patch is an original modification, jointly measurable for measurable pieces,
and retains every local Hölder bound on one common full-measure event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.MetricKolmogorovAgreement
variable {T Ω E : Type*} [TopologicalSpace T] [SeparableSpace T]
  [MeasurableSpace Ω] [TopologicalSpace E] [T2Space E] {P : Measure Ω}
lemma ae_equal_continuous_modifications (Y Z : T → Ω → E)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hZ : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (heq : ∀ t, Y t =ᵐ[P] Z t) :
    ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  obtain ⟨S,hSc,hSd⟩ := exists_countable_dense T
  have : Countable S := hSc.to_subtype
  have hS : ∀ᵐ ω ∂P, ∀ t : S, Y t ω = Z t ω := ae_all_iff.mpr (fun t ↦ heq t)
  filter_upwards [hY,hZ,hS] with ω hY hZ hS
  have h := hSd.denseRange_val.equalizer hY hZ (funext hS)
  exact congrFun h
end BCCK.MetricKolmogorovAgreement

namespace BCCK.MetricKolmogorovPatching
variable {T Ω E : Type*} [MetricSpace T] [SecondCountableTopology T]
  [MeasurableSpace Ω] [TopologicalSpace E] [T2Space E] {P : Measure Ω}
lemma ae_agree_on_overlap (A B : Set T) (Y Z X : T → Ω → E)
    (hY : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) A)
    (hZ : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Z t ω) B)
    (hYX : ∀ t ∈ A, Y t =ᵐ[P] X t) (hZX : ∀ t ∈ B, Z t =ᵐ[P] X t) :
    ∀ᵐ ω ∂P, ∀ t ∈ A ∩ B, Y t ω = Z t ω := by
  have hY' : ∀ᵐ ω ∂P, Continuous (fun t : ↥(A ∩ B) ↦ Y t ω) := by
    filter_upwards [hY] with ω hω
    exact continuousOn_iff_continuous_domRestrict.mp (hω.mono inter_subset_left)
  have hZ' : ∀ᵐ ω ∂P, Continuous (fun t : ↥(A ∩ B) ↦ Z t ω) := by
    filter_upwards [hZ] with ω hω
    exact continuousOn_iff_continuous_domRestrict.mp (hω.mono inter_subset_right)
  have h := MetricKolmogorovAgreement.ae_equal_continuous_modifications
    (fun t : ↥(A ∩ B) ↦ Y t) (fun t : ↥(A ∩ B) ↦ Z t) hY' hZ'
    (fun t ↦ (hYX t t.property.1).trans (hZX t t.property.2).symm)
  filter_upwards [h] with ω hω
  exact fun t ht ↦ hω ⟨t,ht⟩

noncomputable def patch (A : ℕ → Set T) (hcover : ∀ t, ∃ n, t ∈ A n)
    (Y : ℕ → T → Ω → E) (t : T) (ω : Ω) : E := by
  classical
  exact Y (Nat.find (hcover t)) t ω

omit [MetricSpace T] [SecondCountableTopology T] [TopologicalSpace E] [T2Space E] in
lemma patch_modification (A : ℕ → Set T) (hcover : ∀ t, ∃ n, t ∈ A n)
    (Y : ℕ → T → Ω → E) (X : T → Ω → E)
    (hYX : ∀ n t, t ∈ A n → Y n t =ᵐ[P] X t) :
    ∀ t, patch A hcover Y t =ᵐ[P] X t := by
  classical
  intro t
  exact hYX _ t (Nat.find_spec (hcover t))

lemma ae_patch_agrees (A : ℕ → Set T) (hcover : ∀ t, ∃ n, t ∈ A n)
    (Y : ℕ → T → Ω → E) (X : T → Ω → E)
    (hY : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y n t ω) (A n))
    (hYX : ∀ n t, t ∈ A n → Y n t =ᵐ[P] X t) :
    ∀ᵐ ω ∂P, ∀ n t, t ∈ A n → patch A hcover Y t ω = Y n t ω := by
  classical
  have hnm : ∀ᵐ ω ∂P, ∀ n m, ∀ t ∈ A n ∩ A m, Y n t ω = Y m t ω :=
    ae_all_iff.mpr (fun n ↦ ae_all_iff.mpr (fun m ↦
      ae_agree_on_overlap (A n) (A m) (Y n) (Y m) X (hY n) (hY m) (hYX n) (hYX m)))
  filter_upwards [hnm] with ω hω
  intro n t ht
  exact hω _ n t ⟨Nat.find_spec (hcover t),ht⟩

omit [MetricSpace T] [SecondCountableTopology T] [TopologicalSpace E] [T2Space E] in
lemma measurable_patch [MeasurableSpace T] [MeasurableSpace E]
    (A : ℕ → Set T) (hA : ∀ n, MeasurableSet (A n))
    (hcover : ∀ t, ∃ n, t ∈ A n) (Y : ℕ → T → Ω → E)
    (hY : ∀ n, Measurable (Function.uncurry (Y n))) :
    Measurable (Function.uncurry (patch A hcover Y)) := by
  classical
  exact Measurable.find (p := fun (n : ℕ) (q : T × Ω) ↦ q.1 ∈ A n) hY
    (fun n ↦ (hA n).preimage measurable_fst) (fun q ↦ hcover q.1)

lemma ae_patch_holder_on {E : Type*} [MetricSpace E]
    (A : ℕ → Set T) (hcover : ∀ t, ∃ n, t ∈ A n)
    (Y : ℕ → T → Ω → E) (X : T → Ω → E) (γ : ℕ → ℝ)
    (hY : ∀ n, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y n t ω) (A n))
    (hYX : ∀ n t, t ∈ A n → Y n t =ᵐ[P] X t)
    (hH : ∀ n, ∀ᵐ ω ∂P, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ A n, ∀ t ∈ A n,
      dist (Y n s ω) (Y n t ω) ≤ K*dist s t^(γ n)) :
    ∀ᵐ ω ∂P, ∀ n, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ A n, ∀ t ∈ A n,
      dist (patch A hcover Y s ω) (patch A hcover Y t ω) ≤ K*dist s t^(γ n) := by
  have ha := ae_patch_agrees A hcover Y X hY hYX
  have hh : ∀ᵐ ω ∂P, ∀ n, ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ A n, ∀ t ∈ A n,
      dist (Y n s ω) (Y n t ω) ≤ K*dist s t^(γ n) := ae_all_iff.mpr hH
  filter_upwards [ha,hh] with ω ha hh
  intro n
  obtain ⟨K,hK,hbound⟩ := hh n
  refine ⟨K,hK,?_⟩
  intro s hs t ht
  rw [ha n s hs,ha n t ht]
  exact hbound s hs t ht
end BCCK.MetricKolmogorovPatching
