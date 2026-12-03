module
public import BCCK.HilbertImageBall
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-! # Closed bounded Hilbert images without global range density

Restrict the actual codomain to the closure of the genuine range, where density
is derived. Uniform energy bounds survive ambient Hilbert limits even when
the original image lies in a proper spatial support subspace.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BCCK.HilbertImageBallClosure
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : F →L[ℝ] H)

/-- The actual closed range closure, not an assumed full ambient space. -/
def closureRange : ClosedSubmodule ℝ H where
  toSubmodule := j.range.topologicalClosure
  isClosed' := j.range.isClosed_topologicalClosure

/-- The same original map with its literal codomain restricted to its range closure. -/
def restricted : F →L[ℝ] closureRange j :=
  j.codRestrict (closureRange j).toSubmodule (fun u ↦
    j.range.le_topologicalClosure ⟨u,rfl⟩)

omit [CompleteSpace F] [CompleteSpace H] in
/-- Actual restricted density follows from the definition of range closure. -/
theorem denseRange_restricted : DenseRange (restricted j) := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  have hx : (x : H) ∈ closure (Set.range j) := x.property
  obtain ⟨y,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hx ε hε
  exact ⟨u,hu⟩

/-- Bounded energy passes through Hilbert limits without a global density premise. -/
theorem exists_image_of_tendsto (M : ℝ) (hM : 0 ≤ M) (u : ℕ → F)
    (hb : ∀ n, ‖u n‖ ≤ M) {f : H}
    (hl : Tendsto (fun n ↦ j (u n)) atTop (𝓝 f)) : ∃ v : F, j v = f ∧ ‖v‖ ≤ M := by
  have hf : f ∈ closureRange j := (closureRange j).isClosed.mem_of_tendsto hl
    (Eventually.of_forall (fun n ↦ j.range.le_topologicalClosure ⟨u n,rfl⟩))
  have hl' : Tendsto (fun n ↦ restricted j (u n)) atTop (𝓝 (⟨f,hf⟩ : closureRange j)) :=
    tendsto_subtype_rng.mpr hl
  obtain ⟨v,hv,hn⟩ := HilbertImageBall.exists_image_of_tendsto (restricted j)
    (denseRange_restricted j) M hM u hb hl'
  exact ⟨v,congrArg Subtype.val hv,hn⟩
end BCCK.HilbertImageBallClosure
