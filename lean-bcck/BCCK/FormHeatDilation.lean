module
public import BCCK.SemigroupGeneratorDilation
public import BCCK.ClosedFormAssociation

/-! Quadratic scaling of an honest given energy domain implies heat intertwining.
The domain map is onto and commutes with the actual ambient isometry. -/
@[expose] public section
open Set
open scoped Topology
noncomputable section
namespace BCCK.FormHeatDilation
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (U : H ≃ₗᵢ[ℝ] H) (e : V ≃ₗ[ℝ] V) (c : ℝ)
  (hamb : ∀ v, j (e v) = U (j v))
  (hquad : ∀ v, ClosedFormAssociation.energy j (e v) (e v) =
    c * ClosedFormAssociation.energy j v v)

omit [CompleteSpace V] [CompleteSpace H] in
/-- Polarization converts genuine quadratic scaling into the full bilinear identity. -/
theorem energy_add (u v : V) :
    ClosedFormAssociation.energy j (u+v) (u+v) =
      ClosedFormAssociation.energy j u u + 2 * ClosedFormAssociation.energy j u v +
        ClosedFormAssociation.energy j v v := by
  simp only [ClosedFormAssociation.energy,map_add,inner_add_left,inner_add_right]
  rw [real_inner_comm v u,real_inner_comm (j v) (j u)]
  ring

include hquad in
omit [CompleteSpace V] [CompleteSpace H] in
theorem energy_map (u v : V) :
    ClosedFormAssociation.energy j (e u) (e v) = c * ClosedFormAssociation.energy j u v := by
  have hh := hquad (u+v)
  rw [map_add,energy_add,energy_add,hquad u,hquad v] at hh
  linarith

include hamb hquad in
omit [CompleteSpace V] [CompleteSpace H] in
/-- The entire honest weak graph transports, with the exact unbounded generator factor. -/
theorem weakGraph_scaling {f a : H} (ha : ClosedFormAssociation.WeakGraph j f a) :
    ClosedFormAssociation.WeakGraph j (U f) (c • U a) := by
  rcases ha with ⟨u,hu,hw⟩
  refine ⟨e u,by rw [hamb,hu],fun w ↦ ?_⟩
  have he := energy_map j e c hquad u (e.symm w)
  rw [e.apply_symm_apply,hw] at he
  rw [he,real_inner_smul_left]
  have hi : inner ℝ (U a) (j w) = inner ℝ a (j (e.symm w)) := by
    rw [← U.inner_map_map a (j (e.symm w)),← hamb,e.apply_symm_apply]
  rw [hi]
  ring

omit [CompleteSpace V] [CompleteSpace H] in
/-- Weak association itself supplies symmetry; no target semigroup symmetry is assumed. -/
theorem generator_symmetric (A : H →ₗ.[ℝ] H)
    (hassoc : ∀ f a, (f,a) ∈ A.graph ↔ ClosedFormAssociation.WeakGraph j f a)
    (u v : A.domain) : inner ℝ (A u) (v : H) = inner ℝ (u : H) (A v) := by
  obtain ⟨x,hx,hux⟩ := (hassoc u (A u)).mp (A.mem_graph u)
  obtain ⟨y,hy,hvy⟩ := (hassoc v (A v)).mp (A.mem_graph v)
  have hx' := hux y
  have hy' := hvy x
  have he : ClosedFormAssociation.energy j x y = ClosedFormAssociation.energy j y x := by
    simp only [ClosedFormAssociation.energy,real_inner_comm]
  rw [hy] at hx'
  rw [hx] at hy'
  rw [he] at hx'
  rw [real_inner_comm (u : H) (A v)] at hy'
  linarith

include hamb hquad in
omit [CompleteSpace V] [CompleteSpace H] in
/-- Actual full associated-generator domain invariance is derived from the form equation. -/
theorem generator_scaling (A : H →ₗ.[ℝ] H)
    (hassoc : ∀ f a, (f,a) ∈ A.graph ↔ ClosedFormAssociation.WeakGraph j f a)
    (u : A.domain) : ∃ v : A.domain, (v : H) = U u ∧ A v = c • U (A u) := by
  exact (LinearPMap.mem_graph_iff _).mp ((hassoc _ _).mpr
    (weakGraph_scaling j U e c hamb hquad ((hassoc _ _).mp (A.mem_graph u))))

include hamb hquad in
omit [CompleteSpace V] in
/-- Given-form quadratic scaling derives exact heat-operator scaling on the original L² space. -/
theorem intertwining (hcpos : 0 < c) (P : ℝ → H →L[ℝ] H)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (P s).comp (P t) = P (s+t))
    (A : H →ₗ.[ℝ] H)
    (hgen : ∀ f a : H, HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0 ↔
      (f,a) ∈ A.graph)
    (hc : ∀ f : H, Continuous (fun t : ℝ ↦ P t f))
    (hz : P 0 = ContinuousLinearMap.id ℝ H) (hd : Dense (A.domain : Set H))
    (hassoc : ∀ f a, (f,a) ∈ A.graph ↔ ClosedFormAssociation.WeakGraph j f a)
    (t : ℝ) (ht : 0 ≤ t) :
    (P t).comp U.toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp (P (c*t)) := by
  exact SemigroupGeneratorDilation.intertwining P hadd A hgen hc hz
    (generator_symmetric j A hassoc) hd U.toContinuousLinearEquiv.toContinuousLinearMap
    c hcpos (generator_scaling j U e c hamb hquad A hassoc) t ht
end BCCK.FormHeatDilation
