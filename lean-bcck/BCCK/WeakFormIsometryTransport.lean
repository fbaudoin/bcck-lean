module
public import BCCK.ClosedFormAssociation

/-! # Honest weak-form graphs transport through actual ambient-preserving isometries

Only the genuine onto isometry and its exact original ambient inclusion
identity are inputs. Both the full bilinear energy and the entire weak graph
are derived; no target associated-generator conclusion is supplied.
-/

@[expose] public section
open scoped InnerProductSpace
noncomputable section
namespace BCCK.WeakFormIsometryTransport
variable {F G H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (e : F ≃ₗᵢ[ℝ] G) (j : F →L[ℝ] H) (k : G →L[ℝ] H)
  (he : ∀ u, j u = k (e u))

include he in
theorem energy_map (u v : F) :
    ClosedFormAssociation.energy k (e u) (e v) = ClosedFormAssociation.energy j u v := by
  simp only [ClosedFormAssociation.energy,e.inner_map_map,← he]

include e he in
theorem weakGraph_iff (f a : H) :
    ClosedFormAssociation.WeakGraph j f a ↔ ClosedFormAssociation.WeakGraph k f a := by
  constructor
  · rintro ⟨u,hu,hw⟩
    refine ⟨e u,(he u).symm.trans hu,?_⟩
    intro v
    calc
      _ = ClosedFormAssociation.energy j u (e.symm v) := by
        simpa only [e.apply_symm_apply] using energy_map e j k he u (e.symm v)
      _ = _ := hw (e.symm v)
      _ = _ := by rw [he,e.apply_symm_apply]
  · rintro ⟨u,hu,hw⟩
    refine ⟨e.symm u,?_,?_⟩
    · have ht : j (e.symm u) = k u := by
        simpa only [e.apply_symm_apply] using he (e.symm u)
      exact ht.trans hu
    · intro v
      calc
        _ = ClosedFormAssociation.energy k u (e v) := by
          simpa only [e.apply_symm_apply] using (energy_map e j k he (e.symm u) v).symm
        _ = _ := hw (e v)
        _ = _ := by rw [← he]
end BCCK.WeakFormIsometryTransport
