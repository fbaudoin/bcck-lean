module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The actual real oscillation of a bounded function on nested nonempty sets. -/
@[expose] public section
open Set
noncomputable section
namespace BCCK.BoundedOscillation
variable {A : Type*}

/-- Literal supremum minus infimum of the image. -/
def value (f : A → ℝ) (S : Set A) : ℝ := sSup (f '' S) - sInf (f '' S)

/-- The original values lie between their actual infimum and supremum. -/
theorem point_bounds (f : A → ℝ) (S : Set A) (hu : BddAbove (f '' S))
    (hl : BddBelow (f '' S)) {x : A} (hx : x ∈ S) :
    sInf (f '' S) ≤ f x ∧ f x ≤ sSup (f '' S) :=
  ⟨csInf_le hl (mem_image_of_mem f hx), le_csSup hu (mem_image_of_mem f hx)⟩

/-- Every pair of actual values is controlled by the literal oscillation. -/
theorem pair_le (f : A → ℝ) (S : Set A) (hu : BddAbove (f '' S))
    (hl : BddBelow (f '' S)) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ value f S := by
  obtain ⟨hxl,hxu⟩ := point_bounds f S hu hl hx
  obtain ⟨hyl,hyu⟩ := point_bounds f S hu hl hy
  rw [abs_le]
  dsimp only [value]
  constructor <;> linarith

/-- A genuine all-pairs bound controls the actual oscillation. -/
theorem le_of_pairs (f : A → ℝ) (S : Set A) (hS : S.Nonempty) (q : ℝ)
    (hp : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ q) : value f S ≤ q := by
  have hSup : ∀ y ∈ S, sSup (f '' S) ≤ q + f y := by
    intro y hy
    apply csSup_le (hS.image f)
    rintro _ ⟨x,hx,rfl⟩
    have hh := hp x hx y hy
    have hs := le_abs_self (f x - f y)
    linarith
  have hInf : sSup (f '' S) - q ≤ sInf (f '' S) := by
    apply le_csInf (hS.image f)
    rintro _ ⟨y,hy,rfl⟩
    have hh := hSup y hy
    linarith
  dsimp only [value]
  linarith

/-- Nesting of actual sets gives monotonicity without any continuity assumption. -/
theorem mono (f : A → ℝ) {S T : Set A} (hS : S.Nonempty) (hST : S ⊆ T)
    (hu : BddAbove (f '' T)) (hl : BddBelow (f '' T)) : value f S ≤ value f T := by
  have hs : sSup (f '' S) ≤ sSup (f '' T) := by
    apply csSup_le (hS.image f)
    rintro _ ⟨x,hx,rfl⟩
    exact le_csSup hu (mem_image_of_mem f (hST hx))
  have hi : sInf (f '' T) ≤ sInf (f '' S) := by
    apply le_csInf (hS.image f)
    rintro _ ⟨x,hx,rfl⟩
    exact csInf_le hl (mem_image_of_mem f (hST hx))
  dsimp only [value]
  linarith

/-- Ordinary pointwise bounds give the two actual image boundedness witnesses. -/
theorem bounded (f : A → ℝ) (S : Set A) (m M : ℝ)
    (hb : ∀ x ∈ S, m ≤ f x ∧ f x ≤ M) :
    BddBelow (f '' S) ∧ BddAbove (f '' S) := by
  constructor
  · refine ⟨m, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hb x hx).1
  · refine ⟨M, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hb x hx).2

end BCCK.BoundedOscillation
