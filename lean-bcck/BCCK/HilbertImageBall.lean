module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Actual closed bounded-energy images in the original Hilbert topology

Hahn–Banach and the genuine Hilbert adjoint identify each image ball by all
ambient test inequalities. The image is closed, and ambient limits of uniformly
energy-bounded vectors retain actual energy preimages. No compactness,
separability or target lower-semicontinuity premise is supplied.
-/

@[expose] public section
open Set Filter
open scoped InnerProductSpace InnerProduct Topology
noncomputable section
namespace BCCK.HilbertImageBall
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : F →L[ℝ] H)

include j in
theorem injective_adjoint (hd : DenseRange j) : Function.Injective j.adjoint := by
  apply LinearMap.ker_eq_bot.mp
  rw [← j.orthogonal_range]
  exact Submodule.topologicalClosure_eq_top_iff.mp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hd)

/-- Exact dual characterization of a bounded actual Hilbert-image ball. -/
theorem exists_image_norm_le_iff (hd : DenseRange j) (M : ℝ) (hM : 0 ≤ M) (f : H) :
    (∃ u : F, j u = f ∧ ‖u‖ ≤ M) ↔
      ∀ h : H, |inner ℝ f h| ≤ M * ‖j.adjoint h‖ := by
  constructor
  · rintro ⟨u,rfl,hu⟩ h
    rw [← j.adjoint_inner_right]
    calc
      _ ≤ ‖u‖ * ‖j.adjoint h‖ := by
        simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u (j.adjoint h)
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · intro hb
    let eqv := LinearEquiv.ofInjective j.adjoint.toLinearMap (injective_adjoint j hd)
    let L : j.adjoint.range →ₗ[ℝ] ℝ :=
      (innerSL ℝ f).toLinearMap.comp eqv.symm.toLinearMap
    have hbound (v : j.adjoint.range) : ‖L v‖ ≤ M * ‖v‖ := by
      have hp : j.adjoint (eqv.symm v) = (v : F) :=
        LinearEquiv.ofInjective_symm_apply j.adjoint.toLinearMap v
      change |inner ℝ f (eqv.symm v)| ≤ M * ‖(v : F)‖
      simpa only [hp] using hb (eqv.symm v)
    let ell : j.adjoint.range →L[ℝ] ℝ := L.mkContinuous M hbound
    obtain ⟨g,hg,hgn⟩ := exists_extension_norm_eq j.adjoint.range ell
    let u : F := (InnerProductSpace.toDual ℝ F).symm g
    have hu : ‖u‖ ≤ M := by
      rw [show ‖u‖ = ‖g‖ from (InnerProductSpace.toDual ℝ F).symm.norm_map g, hgn]
      exact LinearMap.mkContinuous_norm_le L hM hbound
    refine ⟨u,?_,hu⟩
    apply ext_inner_right ℝ
    intro h
    rw [← j.adjoint_inner_right]
    change inner ℝ ((InnerProductSpace.toDual ℝ F).symm g) (j.adjoint h) = _
    rw [InnerProductSpace.toDual_symm_apply]
    have he := hg ⟨j.adjoint h,⟨h,rfl⟩⟩
    change g (j.adjoint h) = L ⟨j.adjoint h,⟨h,rfl⟩⟩ at he
    rw [he]
    change inner ℝ f (eqv.symm (eqv h)) = _
    rw [LinearEquiv.symm_apply_apply]

theorem isClosed_imageBall (hd : DenseRange j) (M : ℝ) (hM : 0 ≤ M) :
    IsClosed {f : H | ∃ u : F, j u = f ∧ ‖u‖ ≤ M} := by
  have he : {f : H | ∃ u : F, j u = f ∧ ‖u‖ ≤ M} =
      ⋂ h : H, {f : H | |inner ℝ f h| ≤ M * ‖j.adjoint h‖} := by
    ext f
    simpa only [mem_ofPred_eq, mem_iInter] using exists_image_norm_le_iff j hd M hM f
  rw [he]
  exact isClosed_iInter (fun _ ↦ isClosed_le (by fun_prop) continuous_const)

/-- Ambient limits of uniformly energy-bounded vectors retain an actual energy preimage. -/
theorem exists_image_of_tendsto (hd : DenseRange j) (M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → F) (hb : ∀ n, ‖u n‖ ≤ M) {f : H}
    (hl : Tendsto (fun n ↦ j (u n)) atTop (𝓝 f)) : ∃ v : F, j v = f ∧ ‖v‖ ≤ M :=
  (isClosed_imageBall j hd M hM).mem_of_tendsto hl
    (Eventually.of_forall (fun n ↦ ⟨u n,rfl,hb n⟩))
end BCCK.HilbertImageBall
