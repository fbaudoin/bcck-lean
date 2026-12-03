module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The actual moment supremum on the positive-time source cylinder -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace BCCK.SourceWindowMoment

variable {X Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (U : ℝ → X → Ω → ℝ) (q T : ℝ)

/-- The original (K_{T'}) is the real supremum over exactly ((0,T']\times X). -/
def supNorm : ℝ := sSup ((fun w : ℝ × X ↦ lpNorm (U w.1 w.2) (ENNReal.ofReal q) P) ''
  (Ioc (0:ℝ) T ×ˢ (univ : Set X)))

/-- Any finite uniform moment majorant bounds the original supremum and
the original supremum is a uniform majorant on the entire stated window. -/
theorem spec (x : X) (hT : 0 < T) {M : ℝ}
    (hM : ∀ t ∈ Ioc (0:ℝ) T, ∀ z : X, lpNorm (U t z) (ENNReal.ofReal q) P ≤ M) :
    0 ≤ supNorm P U q T ∧ supNorm P U q T ≤ M ∧
      ∀ t ∈ Ioc (0:ℝ) T, ∀ z : X, lpNorm (U t z) (ENNReal.ofReal q) P ≤ supNorm P U q T := by
  let A := (fun w : ℝ × X ↦ lpNorm (U w.1 w.2) (ENNReal.ofReal q) P) ''
    (Ioc (0:ℝ) T ×ˢ (univ : Set X))
  have hAT : lpNorm (U T x) (ENNReal.ofReal q) P ∈ A :=
    ⟨(T,x), ⟨⟨hT,le_rfl⟩, mem_univ _⟩, rfl⟩
  have hbound : ∀ a ∈ A, a ≤ M := by
    rintro _ ⟨⟨t,z⟩,ht,rfl⟩
    exact hM t ht.1 z
  have hA : BddAbove A := ⟨M,hbound⟩
  refine ⟨lpNorm_nonneg.trans (le_csSup hA hAT), csSup_le ⟨_,hAT⟩ hbound, ?_⟩
  intro t ht z
  exact le_csSup hA ⟨(t,z), ⟨ht,mem_univ _⟩, rfl⟩

end BCCK.SourceWindowMoment
