module
public import BCCK.VectorL2Fubini

/-! # Original Hilbert integrands with time and samples in their actual order

The genuine vector-valued Fubini equivalence and literal measure-preserving
swap identify random temporal-Hilbert vectors with original time/sample
Hilbert fields. Pure rows retain their actual original sample representatives.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.HilbertIntegrandFubini
variable {A B H : Type*} [MeasurableSpace A] [MeasurableSpace B]
  (ν : Measure A) (μ : Measure B) [SigmaFinite ν] [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The actual double sample/time swap is the identity on original L² classes. -/
theorem swap_inverse (f : Lp H 2 (ν.prod μ)) :
    Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ))
      (Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := μ) (ν := ν)) f) = f := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  change Lp.compMeasurePreserving id (MeasurePreserving.id (ν.prod μ)) f = f
  exact Lp.compMeasurePreserving_id_apply f

/-- Genuine onto swap of the original product measures, not an unrelated Hilbert-space model. -/
def swap : Lp H 2 (μ.prod ν) ≃ₗᵢ[ℝ] Lp H 2 (ν.prod μ) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
    (fun f ↦ ⟨Lp.compMeasurePreserving Prod.swap
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)) f, swap_inverse ν μ f⟩)

/-- Actual random temporal Hilbert vectors are exactly original time/sample Hilbert-L² fields. -/
def equivalence : Lp (Lp H 2 ν) 2 μ ≃ₗᵢ[ℝ] Lp H 2 (ν.prod μ) :=
  (VectorL2Fubini.equivalence (E := H) μ ν).trans (swap (H := H) ν μ)

omit [CompleteSpace H] in
/-- The canonical swapped product class keeps its literal original sample/time representative. -/
theorem swap_ae (f : Lp H 2 (μ.prod ν)) :
    swap (H := H) ν μ f =ᵐ[ν.prod μ] (fun q ↦ f (q.2, q.1)) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_swap (μ := ν) (ν := μ))

/-- Actual pure random temporal rows keep their ORIGINAL deterministic time field and random scalar. -/
theorem equivalence_row_ae (f : Lp H 2 ν) (g : Lp ℝ 2 μ) :
    equivalence (H := H) ν μ (PAM.ScalarTensorLp.row μ f g) =ᵐ[ν.prod μ]
      (fun q ↦ g q.2 • f q.1) := by
  change swap (H := H) ν μ
    (PAM.L2Fubini.uncurry μ ν (PAM.ScalarTensorLp.row μ f g)) =ᵐ[ν.prod μ] _
  rw [PAM.L2Fubini.uncurry_row]
  have hp := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
    (PAM.L2Fubini.row_ae_eq μ ν f g)
  exact (swap_ae ν μ _).trans hp

end BCCK.HilbertIntegrandFubini
