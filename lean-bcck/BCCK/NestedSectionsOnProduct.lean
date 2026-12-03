module
public import BCCK.NestedL2Sections
/-! # Product-a.e. class sections from iterated section identities

Canonical nested L² product representatives justify Fubini without assuming
joint measurability of arbitrary evaluations of nested L² representatives.
-/
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.NestedSectionsOnProduct
variable {A X Ω : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Ω]
  (ν : Measure A) (μ : Measure X) (P : Measure Ω)
  [SigmaFinite ν] [SigmaFinite μ] [SigmaFinite P]

/-- A literal jointly measurable scalar comparison on a measurable region
gives actual sample-class identities for product-a.e. original parameters. -/
theorem of_iterated (f : Lp (Lp ℝ 2 P) 2 (ν.prod μ))
    (S : Set (A × X)) (hS : MeasurableSet S) (g : (A × X) × Ω → ℝ) (hg : Measurable g)
    (h : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, (t,x) ∈ S →
      (f (t,x) : Ω → ℝ) =ᵐ[P] (fun ω ↦ g ((t,x),ω))) :
    ∀ᵐ q ∂ν.prod μ, q ∈ S → (f q : Ω → ℝ) =ᵐ[P] (fun ω ↦ g (q,ω)) := by
  let F := NestedL2Embedding.embedding (ν.prod μ) P f
  have hf := NestedL2Sections.embedding_sections (ν.prod μ) P f
  have hff := Measure.ae_ae_of_ae_prod hf
  have hm : MeasurableSet {q : (A × X) × Ω | q.1 ∈ S → F q = g q} :=
    (hS.preimage measurable_fst).imp (measurableSet_eq_fun
      (Lp.stronglyMeasurable F).measurable hg)
  have hit : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ᵐ ω ∂P,
      (t,x) ∈ S → F ((t,x),ω) = g ((t,x),ω) := by
    filter_upwards [h,hff] with t ht hf
    filter_upwards [ht,hf] with x hx hf
    by_cases hs : (t,x) ∈ S
    · filter_upwards [hx hs,hf] with ω hω hf
      exact fun _ ↦ hf.trans hω
    · exact Filter.Eventually.of_forall (fun _ hs' ↦ (hs hs').elim)
  have hm' : MeasurableSet {q : A × (X × Ω) |
      (q.1,q.2.1) ∈ S → F ((q.1,q.2.1),q.2.2) = g ((q.1,q.2.1),q.2.2)} :=
    hm.preimage (show Measurable (fun q : A × (X × Ω) ↦ ((q.1,q.2.1),q.2.2)) by
      fun_prop)
  have hfull : ∀ᵐ q ∂ν.prod (μ.prod P),
      (q.1,q.2.1) ∈ S → F ((q.1,q.2.1),q.2.2) = g ((q.1,q.2.1),q.2.2) := by
    apply (Measure.ae_prod_iff_ae_ae hm').mpr
    filter_upwards [hit] with t ht
    exact (Measure.ae_prod_iff_ae_ae
      (hm'.preimage (measurable_const.prodMk measurable_id))).mpr ht
  have hback := (measurePreserving_prodAssoc ν μ P).quasiMeasurePreserving.ae hfull
  have hp : ∀ᵐ q ∂ν.prod μ, ∀ᵐ ω ∂P, q ∈ S → F (q,ω) = g (q,ω) :=
    Measure.ae_ae_of_ae_prod hback
  filter_upwards [hp,hf] with q hq hf
  intro hs
  filter_upwards [hq,hf] with ω hω hf
  exact hf.symm.trans (hω hs)
end BCCK.NestedSectionsOnProduct
