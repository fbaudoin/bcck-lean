module

public import BCCK.NestedL2Rectangles
public import BCCK.GeneratedL2Density
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # The actual nested/product L² equivalence on sigma-finite original measures

Finite-factor rectangles belong to the constructed embedding's closed range.
Generated-set L² density with rectangular finite cutoffs proves surjectivity.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.NestedL2Equivalence
open NestedL2Embedding NestedL2Rectangles
variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
  (ν : Measure T) (μ : Measure X) [SigmaFinite ν] [SigmaFinite μ]

/-- Finite rectangular cutoffs use the original measures, without a finite-volume assumption. -/
def cutoff (n : ℕ) : Set (T × X) := spanningSets ν n ×ˢ spanningSets μ n

/-- The actual canonical embedding is onto on the source's sigma-finite original measures. -/
theorem surjective : Function.Surjective (embedding ν μ) := by
  let M : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) := (embedding ν μ).toLinearMap.range
  have hclosed : IsClosed (M : Set (Lp ℝ 2 (ν.prod μ))) :=
    (embedding ν μ).isometry.isUniformInducing.isComplete_range.isClosed
  have hB n : MeasurableSet (cutoff ν μ n) :=
    (measurableSet_spanningSets ν n).prod (measurableSet_spanningSets μ n)
  have hfin n : (ν.prod μ) (cutoff ν μ n) ≠ ∞ := by
    rw [cutoff, Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_spanningSets_lt_top ν n).ne
      (measure_spanningSets_lt_top μ n).ne
  have hmono : Monotone (cutoff ν μ) := fun _ _ hij ↦
    Set.prod_mono (monotone_spanningSets ν hij) (monotone_spanningSets μ hij)
  have hcover : (ν.prod μ) (⋃ n, cutoff ν μ n)ᶜ = 0 := by
    have hu : (⋃ n, cutoff ν μ n) = univ := by
      apply Set.eq_univ_of_forall
      intro p
      refine mem_iUnion.mpr ⟨max (spanningSetsIndex ν p.1) (spanningSetsIndex μ p.2), ?_⟩
      exact ⟨mem_spanningSets_of_index_le ν p.1 (le_max_left _ _),
        mem_spanningSets_of_index_le μ p.2 (le_max_right _ _)⟩
    rw [hu, compl_univ, measure_empty]
  have hall : M = ⊤ := by
    apply GeneratedL2Density.eq_top_of_generateFrom_cutoffs M hclosed _
      generateFrom_prod.symm isPiSystem_prod (cutoff ν μ) hB hmono hfin hcover
    · intro n c
      exact rectangle_in_range ν μ (measurableSet_spanningSets ν n)
        (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top ν n).ne
        (measure_spanningSets_lt_top μ n).ne c
    · intro n c s hs
      rcases hs with ⟨u, hu, v, hv, rfl⟩
      have he : (u ×ˢ v) ∩ cutoff ν μ n =
          (u ∩ spanningSets ν n) ×ˢ (v ∩ spanningSets μ n) := by
        ext p
        simp only [cutoff, mem_inter_iff, mem_prod]
        tauto
      have hm := rectangle_in_range ν μ (hu.inter (measurableSet_spanningSets ν n))
        (hv.inter (measurableSet_spanningSets μ n))
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top ν n).ne (measure_mono inter_subset_right))
        (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_right)) c
      change _ ∈ Set.range (embedding ν μ)
      convert hm using 1; simp only [he]
  intro f
  have hf : f ∈ M := by rw [hall]; exact Submodule.mem_top
  exact hf

/-- The genuine canonical linear isometric equivalence of original nested and product L². -/
def equivalence : Lp (Lp ℝ 2 μ) 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 (ν.prod μ) :=
  LinearIsometryEquiv.ofSurjective (embedding ν μ) (surjective ν μ)

/-- The equivalence retains every actual elementary representative, not a new unrelated isomorphism. -/
theorem equivalence_elementary (f : Lp.simpleFunc (Lp ℝ 2 μ) 2 ν) :
    equivalence ν μ (f : Lp (Lp ℝ 2 μ) 2 ν) = elementary ν μ f :=
  embedding_elementary ν μ f

end BCCK.NestedL2Equivalence
