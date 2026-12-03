module
public import BCCK.NestedL2Sections
public import BCCK.FiniteProductL2Tensor
/-! # Actual sample L² sections after original time/sample/space reassociation

Original sigma-finite product measures and their genuine coordinate permutation
identify spatial-L²-valued fields with sample-L²-valued time/space sections.
Sections retain the actual jointly measurable scalar product representative.
No joint point evaluation of arbitrary chosen nested L² representatives is
asserted or assumed.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.SampleL2Sections
variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]
  (ν : Measure A) (P : Measure Ω) (μ : Measure X) [SigmaFinite ν] [SigmaFinite P] [SigmaFinite μ]

/-- The literal original time/space/sample coordinate permutation. -/
def shuffle : (A × X) × Ω ≃ᵐ (A × Ω) × X :=
  (MeasurableEquiv.prodAssoc (α := A) (β := X) (γ := Ω)).trans
    (((MeasurableEquiv.refl A).prodCongr (MeasurableEquiv.prodComm (α := X) (β := Ω))).trans
      (MeasurableEquiv.prodAssoc (α := A) (β := Ω) (γ := X)).symm)

/-- The exact original product measures are preserved by the actual coordinate permutation. -/
theorem measurePreserving_shuffle :
    MeasurePreserving (shuffle (A := A) (Ω := Ω) (X := X))
      ((ν.prod μ).prod P) ((ν.prod P).prod μ) := by
  have ha := measurePreserving_prodAssoc ν μ P
  have hb := (MeasurePreserving.id ν).prod
    (Measure.measurePreserving_swap (μ := μ) (ν := P))
  have hc := (measurePreserving_prodAssoc ν P μ).symm
    (MeasurableEquiv.prodAssoc (α := A) (β := Ω) (γ := X))
  exact hc.comp (hb.comp ha)

/-- The genuine onto scalar L² reordering of the original three product measures. -/
def reorder : Lp ℝ 2 ((ν.prod P).prod μ) ≃ₗᵢ[ℝ] Lp ℝ 2 ((ν.prod μ).prod P) :=
  FiniteProductL2Tensor.pullback ((ν.prod μ).prod P) ((ν.prod P).prod μ)
    shuffle (measurePreserving_shuffle ν P μ)

/-- The SAME original spatial L² fields as genuine sample-L²-valued time/spatial sections. -/
def equivalence : Lp (Lp ℝ 2 μ) 2 (ν.prod P) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 P) 2 (ν.prod μ) :=
  ((NestedL2Equivalence.equivalence (ν.prod P) μ).trans (reorder ν P μ)).trans
    (NestedL2Equivalence.equivalence (ν.prod μ) P).symm

/-- The actual scalar reordering retains its original joint product representative. -/
theorem reorder_ae (f : Lp ℝ 2 ((ν.prod P).prod μ)) :
    reorder ν P μ f =ᵐ[(ν.prod μ).prod P] (fun q ↦ f ((q.1.1,q.2),q.1.2)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_shuffle ν P μ)

/-- The actual sample sections retain the original jointly measurable scalar realization. -/
theorem sections (f : Lp (Lp ℝ 2 μ) 2 (ν.prod P)) :
    ∀ᵐ q ∂ν.prod μ, (equivalence ν P μ f q : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ NestedL2Equivalence.equivalence (ν.prod P) μ f ((q.1,ω),q.2)) := by
  have hs := NestedL2Sections.inverse_sections (ν.prod μ) P
    (reorder ν P μ (NestedL2Equivalence.equivalence (ν.prod P) μ f))
  have hr := Measure.ae_ae_of_ae_prod
    (reorder_ae ν P μ (NestedL2Equivalence.equivalence (ν.prod P) μ f))
  filter_upwards [hs,hr] with q hs hr
  exact hs.symm.trans hr

end BCCK.SampleL2Sections
